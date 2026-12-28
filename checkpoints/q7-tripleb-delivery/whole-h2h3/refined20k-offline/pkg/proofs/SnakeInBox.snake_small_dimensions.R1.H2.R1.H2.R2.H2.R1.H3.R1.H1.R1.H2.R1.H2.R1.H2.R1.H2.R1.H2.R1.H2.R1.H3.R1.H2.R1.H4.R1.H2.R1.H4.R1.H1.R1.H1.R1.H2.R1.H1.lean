import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x153876)) (leaf 0x2023045c8b1)) (.fork (leaf 0x10aa13) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822c456891) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346284d)) (.fork (leaf 0x10616d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433829) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4c821) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235462855)) (.fork (leaf 0x2022043f861) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ea2f45a835) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61dc39833) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1622bc5382f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a626c49883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x188f0a2ac)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1be27c4d88f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x14224447889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc4c839) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d479873)) (.fork (leaf 0x1622bc568a9) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15587a)) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d2394718c5)) (.fork (leaf 0x10f19b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b839) (leaf 0x12581a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1722a453889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x4f01e)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c629451883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1de33c5786f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b7)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35469855)) (.fork (leaf 0x1021f43a86d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b43584d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e2dc53837) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x104147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822c457891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x154878)) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac33863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0x104177) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c456831) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x85)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1d232462889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f821) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3746a855)) (.fork (leaf 0x20220438841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61dc39853) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e2bc5382f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2644a893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1541a815)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18c7112ae)) (leaf 0x1ae324638c3)) (.fork (leaf 0xee19c23827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba35469895)) (.fork (leaf 0x1f61ec3985b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c43786d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x1da2f4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x13623c45883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc56831) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x185703604)) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c31827) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14227c4d81f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e62d4598a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1d22a452889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1b235464859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x6a054)) (.fork (leaf 0x1822e45b839) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bf)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1de39c53867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17a2d452895) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1cc31853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625449883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x19222424809)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1da374668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44888d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc60881)) (.fork (leaf 0x16e29c4b837) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e22c457831) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722844c889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2dc5789f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17def42a6)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f859) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x124898))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2444788b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f891) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043c841) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622bc4782f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d40e815)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 58 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1578fe)) (leaf 0x1ca33462845)) (.fork (leaf 0xee1bc33827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1be27c4d81f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a233c6584f)) (.fork (leaf 0x10416f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1da2c45688d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a8a9) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622bc56891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x184f022aa)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14227c4d88f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635469893)) (.fork (leaf 0x1021e43a839) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622a452889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104159) (leaf 0x5702e)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c62cc51883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722dc59837) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c4778d1)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bb)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722d452835) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3446784f)) (.fork (leaf 0xee1d439833) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec5989b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2dc4b837) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x123896))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c457891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xba15426845)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1816fb2a8)) (leaf 0x1c631c61883)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x10c177) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15229c52889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4788b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x87)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x10a169) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14e29451883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a25449815) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b3)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c436869) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1da2f45688d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x16228448889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12620c09803)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2b452825) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19626c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2dc53897) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e638c69873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1568fc)) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1a433827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x11218f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x79072)) (.fork (leaf 0x1722dc54839) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2e45b837) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xce595242))) (.fork (.fork (leaf 0x109145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d21c434867) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x2022043f879) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2d452835) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61d439833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1622bc5388f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13625c49883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xba1340e80d)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f460881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x2023045f8b1) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1538f6)) (leaf 0x202304588a1)) (.fork (leaf 0x10c15f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c456831) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc35867) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023c460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043c871) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2944a835) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc31853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de2c45788f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a62cc49883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde13c1780f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15787e)) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e26c4781f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762dc59833) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622b45288d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16224447889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2402803004003004)) (.fork (leaf 0x1f22e45b839) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429813) (leaf 0x110a1f)) (.fork (leaf 0x1722dc53837) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822c4578ad) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822fc5d8af) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1558fa)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d2394718a5)) (.fork (leaf 0x14227c4d897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a869) (leaf 0x12589a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762d4598a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc35867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1d22a453889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x5602c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1c629c51883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722dc598a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c4778e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b9)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2e45a835) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xf61dc3a873) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc758af)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12222408809)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43582d) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d42a835) (leaf 0x123816))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822c457831) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5783f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1548f8)) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae35469853)) (.fork (leaf 0x106a0b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1111a7) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0x102169) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f821) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x20220430841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x15e29c4782f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x18ff1862e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1be27c4781f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2cc52895) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2944682d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11620c05803)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c69897)) (.fork (leaf 0x19623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ee2dc59837) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822c4578a9) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e639c728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 63 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15687c)) (leaf 0x1ca31461845)) (.fork (leaf 0xee1bc34867) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c4781f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722c454889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b23544c859)) (.fork (leaf 0x11018f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x73066)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xde1ac3184b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15224444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4688b1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x15a29416825)) (.fork (leaf 0x17a2ec5683d) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x63e)) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a433829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3646a855)) (.fork (leaf 0x2022043f87d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61d439863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625449883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44680d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822c4568a9) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b22844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(finish h)⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e6f52a6)) (leaf 0x18e31461883)) (.fork (leaf 0x1021842f821) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622b448831) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e27c4888f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c48821) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3746a895)) (.fork (leaf 0x20220438861) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xee1cc29833) (leaf 0x120810))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2bc5388f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba1540e815)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18bf102ae)) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e25c4781f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de344678c7)) (.fork (leaf 0x108a0f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2b45288d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224446889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822e45a899) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2cc53897) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822fc5b8af) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1857032aa)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1be2844f89b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722a452889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10c159) (leaf 0x5a034)) (.fork (leaf 0x1822e45b899) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x121892))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4748d1)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bd)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de39c63867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x112a23)) (.fork (leaf 0x1722d44a835) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13625449883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15222414809)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2344580d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc78881)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x102175) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc48831) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xde19c27847)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x181efc2a8)) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2d459893) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1622a453889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4e01c)) (.fork (leaf 0x1722dc5a899) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0xde1b43584b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629451883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e2bc4782f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa25449815) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b5)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1aa34c62855)) (.fork (leaf 0x104a07) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c436831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14620c11803)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ca2d452825) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xd259d338))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc54831) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1887092ac)) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e26c4b81f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d22e454889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12223c46889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45b899) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722dc53897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xced96242))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d45683d) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0xf21a433849) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f871) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2d44a835) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61dc39853) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62ec5989b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346288d)) (.fork (leaf 0x10216d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10f18d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e478881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622b454831) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d639c718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10815f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2023045e8a1) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29046238a4484b7198432b42598cfe28f212bcfe302a23f92106c09b0419095609f881d12ad094e5e5811a84a33c2c790422d958e215c116424f9ef2053c7bd423fa00a08fa126c91912460f020a9c153201d08fe0a9900c847b29345258ba88477218444c423789c22fb426b423594862e6a118c667027d088e5978222845f1b8c36d422d95163194544422b8dc61b9c5d4422991be307446e42279132312c44b4153a012054c80542258e521c9c09c42238d061df2110c0a5027d08462948a88841f23944738ba8832f065c41e8b9a841b03f409f420b91ae312c46a420590462c0c50e40f381e62e62100caa1158e07f642b8a8883f71c845ce41f989b62e720fbc5d3173107d64b880e112ed07ce0b6842a83e31bec38081d083df2e5433f86d283db25e4624897683d71e940f4c8e911c604fa0f3c57911d222720f2c40903c7140426b41e19396274c5d441d1930207420ecc9bf13722ea20eac3dd0786074e1b28367026d03ce079895303a3261409f408d811a02243a341cf972a1b7461886d6839b0494093813c83972414484813881e72e644a780f312a50726815903a82f305e474141c782f23a020e2c1791cfd070e0bc8e7c838305e473d41098212366a0dfc1091b3106f60848d96837704246ca41b98212364a0b1c1631b1906de0b18d8a836b058c6c441b382c6361a0d8c1631b0905960b28d6e835f05946b641ad82ca35aa0d5c1651ad106a60b28d66834f061468641a5830a342a0d1c1851a1106860c28d06833f05dc675417d82fa336a0cec17d19b105fe0bf8ccc830f05fc6654173997a061c0b98cae8337061c655419997160bb20cbcb8b05d506565c382d2831f2e1c1684155970e05520c6c8391479062e5ca86dd183a1b6a0c4c6e10cca1ada0c0c81f149e28820bdc81f149e21420bcce77000239e20bac8fd11fe2ea20b8c1e3172905be5038a09027105966b181451ac9058e6c08d8302c31a145ca816f0d0e2e6a084cd8f0296364207cc0f91a71002e0058d491a7205840058183030a35240848cfd1a1a347c0058d4b1a4e34c20b0cd1117aa344a084cd3919e62f3467a400b831204240c28d0f030634040c08cf102fa33840b2816302e205d40bc8161001640e481b8c708017002c63f416182c232320bcc179192d05d60ba8ca482e305c465a416382c633120b2c17b19a504260c2818302ee05f40bf8d231a4a34446898d0d19fa33fc6798ced19b63334084817302ca32b46578ca9193a01a464d4109997a32dc08441899a4e34d20c3c1871932050464d418782ca32720c2cd03028e34120c1c177030233ba0bbc183030a05dc0b98165197e330465c8cad195e32a464e8067193506160bf8cce830705f466e4181830205fc0bd8cd0830305f466f417f998e000c664417d99aa050c66b417b82c605dc661416382e2058c659417182ea05c4651417582f205d464a417982f205ec81b903518dd05ee0058c7c82f30584645417782c605cc658416382e2058c650417182ea05c4649417582ea05dc81a903318d905de0058c7a82eb0584644417382c6059464f416382e2058c648417182e205cc819903118d505ce0058c7882e30584643416582c6323c0b28171205e40b46334171801631d20b2c1611905058e0b18165206240bc6344165801631da0b1cc8502c32e2c640400b970e31ca004c009182a002a0abc0091826002a0a9c0091822002a0a8c009181e002a0a7c009180e002a003c00917e6002a002c0051772001a0a5c005176e001a0a3c005176a001a001c0051766001a000c0011762000a0a2c001175e000a0a1c001175a000a0a0c0011756000a09fcb8d17122e9209ecb8b170e2e8a09ccb89171a2e8209bcb8717162e7a099c00b170a0022098c00b17060022091c00b1702002208ac00b16fe0022089c00b16f60022088c00b16f20022087c00b16ee0022086cb6b0015042e5b3800a820b2d0c0054103967a002a080cb3b001503fe56c800a81fb213c00340fb909a001a07bc84b000d03ce423800681cf211400340e19086001a06fc841000d037641f800681b7203c00140d99016000a06bc801001503563ff800a817b1a7c00340bb8d3a001a05cc69b000d02de34c8006816b1a5c00340b38d2a001a058c693000d02be3488006815b1a3c00340ab8caa000a054c64f0005029e3268002814b17f4003409f8bee001a04ec5f5000d026e2f88006812f17bc00340958bda001a049c5eb000d023e2e18002811716fc00140878b7a000a042c5b90005020e2db800280ff16d4001407d8b62001a03dc5af000d01e62d6800680ef16ac00340758b52001a039c5a7000d01c62d2800680df168c003406d8b3e001a035c569000501a62b3800280cf15940014065800e158c002405f800e1584002405b800e157c0024055800e1574002404d800e156c0024049800e156400240478006155c00040458006155400040438006154c000404180061544000403d8006153c000403b8006153400040378a2a0022018c4af001100be2568008805b0bf4002402b85f20012014c2f70009009e1798004804b0aec000402385720002010c17b0009007e0bc8004803b05dc002401b82e6001200cc0bb0009005e0028021000d0056002801f000d004e002801d000d00460028019000d003e000801300050036000800d0005) (ReplayFast.packedGroup 6 0xf9671c83e39c4a0f6e70783d99bf60f5e6f583d59baa0c1e6e081b9835236b20d8cd53033506a617d8307037206c46ba8d5103510c1e6ce8d9e85f734ec17bcd151a51061e65481868393329c0c341a78392069c17b9020834f069c81441c983920bec17b901e85f7069c813425784ae3f8417d8fd684af095c7f542f585ea3f7c17d8fd485eb095c7f442e985d20bf47bb42e9849e3e0a0e3c1c705fa3dd20e3c24f1f0107160e282fd1ee107161278f7c8387070c0e282f31d4107161808eae83870bfc75e41bd837a070c1798e9e83870c0475641bd85fe3aea0ddc1bb037a0bcc74e41bd86023aaa0ddc2ff1d7106d60da81bb05e63a6a0ddc3011d5106d617f8eb682f305e40da83371ccd06d61828e748367071c0d983371cc906ce1828e72835707140d583371cc506ae1828e708343070c0d083371cc106861828e6e833b06740de80c71af206d20cecd9d1b45066e0cd81bb036606ac6bb419b9b3a36820c3c1a105d20bd40ce818703360c1a0a4c1450322059c0a44143828617242e243d18286173c2e241fd954207f2196c7ef065903061fc899d078d02060a180c1014602021e7cb93153a19b435b425b828a096a108c527042106260c48b9282f700140bd41e583ca2e72004c49500120fc42928538877f2e7426f8c0509b5094e129811e817f051c05f43bd8dae2e521ddc6dd17290ee626f8b9c876b135c5ce43b388562e6a1d8c749172d001e0038804875f1b645ca43ad8db62e521d2c6b917250006000881282a3054456e43a3947e2e6a1d0ca4717350e765208b9a873700144284399947a2e6a1cbca451735055e0ab8532872b03b45c7439392aa2e621c8c95117310b0e00082c2871f254c5cc438d800616ca1c5c14f13cd0e260a281488487090c5cb438782961a82078c0f1171d03a60748b8e81d703ac5c740ef81de2e3a019c14100650e1621a8b9a870710cc5cd438188622e6a1bfc1450cad0ace00382b2848309045cb424b84962e5a123c247172d0df635a8b9286f71adc5c943798d622e4a1bbc15716d90dd65798b9c86e700245ba437195de2e721b7c747172d0db657c8b9c86d72bd45ce436395e22e721b0c4d917390d7e0a185c486bb002429c41ad887210fc5d341a395520adc50e417f8af62e4a063c1ad018e355c6a78d4d171e04b2063c1a3171e349c695817f1a22031c68940cf81a2033c09b435b87c226f41e243598e0e07421abcdd10dd2374a1a9c14110b216442b74307860e32ea17cc2f91ffd0d4617c8ffc8347068c6a142f585ea339a174c2e919ed0d2e5cc88231392253a1a4cb9907c2208c4ab43479fb22b047ed43439dce0d4c77443419c421e4c711433f9e72261c79d43399c421e6471143379cba069472d43359c5e38845f88e2286633b9c4758ee8865f0f045e883ca865b181c3e0432782da10ca192ca9d05a50b860f482e1027d0c8e0d287e9172a127c0308170864305a43f48b948637260c4bf8ba8862b241c48581e383c62e72185cb8f01e22ef407642ad90ca08de2ba8898834b0ab43f98b94833f08dc5ce4185972a1a0c145407b82ca0912039c07300f6225a0c1c42f173505de0a0856e82cb19b45c9416386960cfc1e0410990ae2a6c45040f9972e1d3c616874a81eb2444486813881a73b9c1ab8ee880170c2c18a810902c605f46bf8165034a067c0058177030606146af8d4d1ac2344469380f51a22353467180d3171d03d66758cff01f234446a68cf301e903e66868cfb1a16348469880f91a89067e0cf8d1b1a4e34ba0d2cd27034a34c46a3800b1ac10c566ce8da6861736e46d441af9b3a36920bec1af0616068c6a3817d034a34ca185cd5d0346350469c8d5b1a9e2f5c6a641a382fa349c697417f82e6345a0bec173033e34720b9c1a306160c540be817f060e05ca18ac2f519d10c2e1748cf8860f32dc0318cb8860b39a40038e6a86033a8c0028ea485ff3ac442d8eb285fb3db41fc8f6e85f73f445558fce85f33fec15b8ff885ef406c0ab901c834f408c0049024834b067c69081a705d2060c67e419f834a0bdc17a819e85ef0ba467d42f599c60bd46718b8f0132339217acb9719ca07da179ce9510763a5a176cb97160a0bae335874685d333cc2f48cf485c720844ab42e1903a228206ec89b114215e406e813e85bb271c4e28ba885b72ac454b8a8a85a72a346278a8685a31d345cb42cd90ae2a6c54542cb9f6610f47da42c9972a1b5c056807d027d0b1e5108c4314450b1616087a7041d02b65ca828b015a1b5a160c7a90f5a07a215fcb950ff219f414542bd89ba2e7215dc9f313ea04e215cc6b317250ade58c8b07172e13bc5ce42138426085409b42b58fb62e4a158c86910de04e2031c59700c62e52151c417082a04da14fc8fb120204fa14ecb9912a6310c4aa429b929e2e62106c97b041a25c214ac27302790a4e7d98a531f690a464cc899b027d0a3e5cc813f0b9207444aa42499536217c5434245972e09145e2824885171b4c5ca4287886a2f7c21742838e0a1c045d442818e061c245d4427f8e3e1c7413ec85d027109ee3cd8795175109e63cf8ba884ef295452c8ba8806b00d45c7427593fe27f409c426f9bae37b2135ce2104ee388a134c81d027d099e4bd8c2112e909964ab8b9884c70214054813884c320e4565820a84bf25ec611897884bb)) (q (ReplayFast.packedGroup 6 0xd1c0c382ae83730d1c0c381b883630d1c0c381b082e70d1c0c3817285ef0d1c0c382f71c2d06fe00581be85cf0b9c1f3425785ce095a17ac2e705e90bf617382fc883f12ac20f441d895610720e3c4db038d0ba626d8f5f05d1157e2558f8a8abb12ac7c6416b82d60e2207ccb970e161e3c07c44e5906613921c7c391187e0e3a2adcb93074a30ac15c455994fe1f0a2abcb8f07ba00e407441f79c420a24711409983ee02645cb455586120c3c09b45538bbe25d22a8c1650cd6092a2a7cfb30a663ed22a6c187068e06e413782af06ae36fa2a5c9d1136d152604c829a81d72e3c0758bc501dd151e2c0857102ed15165cb809104e6092a2a1c3431db63afc76345419ba21c0c5c9453f93ba03041e580c9086914f64298859027114ee1e584a30626117229cc52916ba2e7229bca53088e2e6a005c3471b5214dc00544ab9f0a104c7c343479ae205946b942e7868e2e6c7ed84ab05cd14de0be80c688d711ac5cc4535891e0eca027c04f006a00ca299ca6b14d204fa298cd4f025a3532297c08300d204e2271c9bd09c514b65ad89f115f5149607b80df12f5147e248846e85cf2b1c5ca42c385ce0b0a28cc0f701be25d228bc6d3172914565ca86e10cee062a267c1e9099d144e0f4813f103e2282266c4cd11410d561aa813c83132e4c37086650312305c1d245118dc204fa25fc971097e25ec04d813e840f37441038dd2839338843ce8e2282e7349c0b94187839205fc0c3450f9d8e3b6a286cdd10dfe374a285cfb314d63ed2249c8e90925060e5cd818317ee0e0a23cc57908f21232284c9850bba25da283cf951f4d01be5ca81850d0601ba281cdf91c0113de5ca8677075a02e43c344f5972a19dc3c280b9075913ce474848c89e338843d08e2285233ce41488f3a815f1e0c057877c89df099404f829a89db27c4274c823153602da272c815000112862508b9489c7209c03b431986320c4c09b40bf814202fa270c8d9188a236a26fc58911b108b6550822c89bb3a144128e8689b73d8421b8f6289b3177c4bb80a50f05135e4bd809b12e1135633984d38cb20dfa1bac36b18ca0dd2037c06f0759133e09f82e1103a133660b889e8213208c084413b8b9604e206ac0d502162ea209acd4f1a9a04d409d813c89970dfc09c44c985760b32262cf311e8d130603e8071077512fe415897b01ee237a25bc4b7097b07444bb44bb83d204fc41588de896f308c2ef847a896b0de403a837a89672aa40f344b198520ae2257c3f3065d12b641c8abd11bd12ae7ec84a11fb512a60bf8226894f20c440b89f3000112963c7813e89470f1c5fd83c28937380470a4493890e3114249448d8af21232249c58b158e236a246caa10913226c61f889c890f162c56388d88907172c1af447f8aea04e223dc1d1027e20ac4bd40b7943a02dc512447980fa0ae223bc57302ed11ce54d8255904601de44c8077114103ce5cc80f303a2174412a446b83a204fc40e839288cb208c33581a288c30dbc04e82d088bf2e6458b834a88bb03240658136881f0324065840e88b705dc09c445995860dca219c1e90f3610ca22bcb951596061212ec25d1735115635186a51439114e2ba81768827282c5ce841314022e6a228c1690711113e5cc85cb162e10b65cc88230859084e4f689ef0271052609b8213029111365278a51027d050e2ea814288972a74548444982ce0e22207c411081e04da143c287173510fe01c8193006510e6300835e886f27245cc4435863a0c7c09b4433841e1e540f4443193ee10be4188000885b2e644de829a88573e4c7d241c59f123d940e244299e7e3d42213cf151e5d0f9678a8f2887c73bb478143db83423b5a1eccec31dad0c167618edc85ff0c1417f43d79c4e38ea1eace271c810cde6fe8e10860f37f470b42af855e37b2180cdaf1b9106a60d48dc285e736bc6e141c1836a0cdc77741b583420c0476c41a185e606840da81c11d190bce1798ec483430c1c0d083e51ca50c1e17d83e31c790bee17c83db1c510be617b83d91c250bde17b83d71bfd0bde15783d51bdd0abe0dc83071bb106e60d481b91b8906a60d881a91b610566157815885b3142c16c42f18a5e0bc216ac52d08fd066e29682d482e705cc69e819b05f635520d8c17303620bdc69f425784ae0be21f3c3e705f110967d78fc088473ec47df44219f5e3efa20fcf8f1f3d10767c78f9c88373d7417444199e6a3d32205cf371e95101e79a8f4a880b3c2c79144039dc63be2200cee51df10ffe7728efa87fb070c76741799c8e05e21fcce4902f10fd670f8e3287e3387471943ef9c3e38d20dfcdf51c11002e0058de482e706fc0b98d18837f345469641a7a026069a0dbd011034d06be8099016833b404480b40c7818e3732005c0c70016373a0bec19d1b65031e1f781af037e06dc063817d1af90fbe0ce8db687d306746da41a7a02a069a0a9d00702a50be67fa82f886a33fc41a842579f9a095a1f3cfcb04ad0bd67e482f485fb3f1c17a42e99ed60ba20e3cf69038d093e7b3824f05fa3dca127c24f1efd0cde76a830185e63b020e1ce93038506f674881bc83773a3c0dd42ff9d1606d2179c1c105fe0c0474482f31d310c061808ea685ff0bfc75a41799cb205e20d9ce57036506ae72a81aa860b39440d041c187ca07041828e4f066e397a182c3051cd9) (ReplayFast.packedGroup 6 0x7ae16281eb041d012e02580328d0f2cc42f943cb87862f4c1e54235973619e45288234894b1e34252412f854204bc08e415d82ba0e220e0c0cf078106d604783350c8e06d41f1866d03811a161358e0c8157186c0a38532815302a40558a1c8ceb38b46fc83368ce32c0c5cc43d587aa06aa337c8230c7119b62148ed28cbf400459a9002866b2e6477e890b1dfd0a2670d8334850b0a24142813c811f379c3918de8810b023c04283908c9b00f42c8864c8c673e9c7a186328cb70f741e446598b2a3eaa32bc86710da04e232ac1d904c90e765278a2481fb0f5c0d040df81be03ec1ce40e181c203f41ce465387e603141e243c987e603141e446518c8e34e429881b88c9f25d462b89728c9b0ac4270464b86d20f02324c1b10c8f34440668d128c8b157c76f464389b6094a320c85f10ca04e231fca9b144918f63898715027118e65cc89bd04c90e5e04c8390846b08d46248396813b027414e43ed8322064c0e943d387da0f4c1e24637973a102419c4635835638ac71f46338b5e3e520d5c4dd0355068626e81a0836713740d943f989ba0fe20bcc4dd02f106d626e81b487b713741ed41c189ba0702318c7ef077918be0688057006518b659a818c84ff218c13f45039c5e0cd41a085028c5327d419242e183d20b842bc84888c37111429b813c875f2e542c583ae89ef2cbc2f285f28747186c62e83a289eb13dc61184f48c4737443838dd28c4320ac4c0825e8c3f3b9c47a8ee8870b14dc1c240bb896a02ec1bd461d930a024c4bc415789d6055a30dc943127e286a1d1c943127e28721aacb9b073231741d140d39dce3ba406983548c330e9430bcc1706f5185602a805f08d511ee284847a8c271f443ec8ba88c23162c37283bc8adb1b8c37381e0891f001409f4385888a15b200ecb9b0a6a123c00e83848ba707442e985df03d9005604880148a6b14d45cd460f973605b42c4460d952a2acc548429f9dce0a7c7744603971e04942da449f9736127c0f944dd9c9a0a6472540c789ba031c2ff8dc6818f031c6ef45ff9ba2374c6df8be91b7912862508abd173517f633588230bf7286c62e8a1c8bf32e4c3e984aa83e72e6c28081f288ef218c23b45f78c02181409c45f593e2089457d45f392e2314c4b945f19362216c1e145ef9e623eac7a383710b2917b640a80f5000117ae19f8f428bb72e4c37085d78cce0dea2eac9dd0789174e0e8813f105e25ea2e7c92d1439173671082851c450fd63f587c087df0fd41f78e211c4638645f88e0c8abb14a45ce4103943a040c510441f856e2c0c58b8339172d107606687c285d30ba420f41bb85d210720d5c1ab037513760638de0883f157420f424f8aba3e6a0e1c24f1e7e3d5a0dec1bd09ba070c76845c7837a3b322afc1bd1d95093e127855e838f3d6c0e344a195a2128214ccb930fbe2e5c14c8b8e8b7331442dc45a7808a169a0c6c18d1735139642984e4894f217c2534431923e10c221fc7150b9610e2188c311087d0c9e5cd8501064d11462ba8352881b1034228438f871e2e620c7c825031d0b3e4128b87059d15062a08dd286030bfc180411d814204722e2c87510e604e22e1c823153622621b5cb2906d517065818b9c86e33d640e3416f82de0dc22dfc90717390dd61ba8b9c875f1b941d74377962a0dda1e6c3f3079916f60bf8378819b03345c745bb823a2efc08f4347868e10722dcc7e910ea16b22dbc33f1731048608e8bc1024116d65c780910615065641281948b6727a455e844a8b633d0c2d7c55f1eaa093a2d6c0bf0f8116ae5308fb4850337441408dd2841337441048dd28a231b9428843599ba2374c2868358817f1c7c38e8138817702ec09f4015802e00540088271017d04d600b8015026a2e3a15ac2b50f8a30e43e145a9919e3b4a2d3c2bb10320002214cee717fe3ba20e2c429038909f6431827c8b4b164c46c45a38f0630bc3c0418d957a06322d0c66b153a287214ace0d0682385471541b1971e349c0d840bf839a02fa138c2710529167e1d98029070516763338a1c8b372e543708677075916665598ac506350ce65ce8501042e0efa191c917123604e20d6c321064504ae7108e2306721e8c5d44129825204ac0d681cc866b38c419a8e0d1c2907260e484f1027d08860578783044225d22cbcf591f56071c2cac55d1f3116265cd8491076516065cd8491070511162228a53173515fe30586090271149629282288233045c5e7811888a30644228456b8c1615aa2bec165143515ee0b083888aef1c845948afa8adf1fac3be439d97360e84618839c80a7014c129409981322e3a2b6c533000604f22b5c7d30f8515a650f8c2b1449159e029811e8acb00fc0754563906a0002176cb970e2e0bb22b0c3311de103de450807701ed091e4118a9b114211cc07bc0f7027d00861218021048d136e094812b174d057e0a6815f071112ae5c9866b153a0de20d8c1b10a61106e302858f08a50fa655c88e709c10d1e26d841a838b12ac26d81c4849f136c12742ff868e0fa20d0c4dd05fd061e1a384dd030e068476e41bb89ba06ea17dc347030e0bec72041bd89ba06f21fec4dd07f905f61a3817c818f0d1c06341b5868e13740c381b487b7061c1a384dd07b50be61a3818705f107060c3834709ba070478141a9830e0d1c0d443e7830e0d1c17d8e3a855f))) (q (q (ReplayFast.packedGroup 6 0x760728365059e0b6424082df02b212641a88b9b0812149c18b83ed08de2a742f387eb104a1c8c5f68219042e131c0e9845d00ba013c019817f0bf200741a28262803b00742c4828702aa0584016802f0f0e0a1409e847d01220a5c120426386b6089a072c695062e149c19783f281c72aa441283c506b60d2c19582ad10be2a0c13185f70f99008602e803301c603940104695920610fa05ec0b1017a1dfa13fc86b0b65090e3e0827f136d08f62e286950f8a26dc55d89b904790086010815504851a762998475926e07443338a1a847b1f643e8823d153a27a42e28a910ad22abc585861282af11d40ab411b804e046a015c69d004f009c015834c8ec7030c09b41c187e607023b0c05b00ca199c05d8a1a8ebf064409b475d80c20fcc475834c86572094195873c8d970a941f980c500c21b2a1c5c90716ba2c0c4f8857680f31c14141807900fa0c6c1c5475b8c26156a3acc857153627a454845298a522d745ce411d824a04723abce2b03651c4e2af87128eab02d41634753809a19a425247519536215c545474b8c921d2a328cb8f1a4e19423a7cef505891d3607e834103411d2e18086c08e93208c44c47479046228a3a2c855115622823a1c3dd07950a7e20982cc81a7034c0a3829e8deb179c4bb437383a21bd418d431393a62cb43fd837285870c4c16141a78392000c32f415382a6069a303c977188a25d221fcb610c0e10fa1d1cb1708be0d243a183a28d93085c18f86c908691d0658b86a08e7f0d041ea46a18ba21a8226cc4d90e651cf627780f704c91cee4c285c9071d1cde7a181c6879b03141e647358b8e3b7a364c1d30111087e364829e8103087c0404185830a2e52399c1e90976162c270409d813a1dfa398c0cf0799061609c85910fd20612397c60b0c1215fc109872d9032158a301c0cd0c05129638584a50ea106de15b8b0306c106760ce81b68e572e6c34183548e4f1c2c3f487ca8ddb1bac3768ba88e4b163415d471b98160d8238cc9f3085d1c560b982f28e273b7c388cef50d151c3e0e981e28cbb27d438e865d0ce60dfa1aacb9b165e20e41aa42959bf238045cb830705291c36270806d09111c1e2bf854a87170b741c546338c12152a0d0cdf905f22e5c07e86850341116659684588beb26144bc44f989f2139c1df45ed96062ca42fa44058c663eda1fecfb3070a3ed21dec58707790b0e1b282c287f3217402385ec837b0fe40de417982f206f20d7c17907f9054e0a981ae833b054c0ce42c5858a1012381c2c51e3d1a2e1628f1c818f031c34541b39c8a06ca344cddd0d1117d65ae85f48df326f44ee89c9078e2e3c06240ed853203b22c1c583172510be482842e89f713ec5ce464d8076193230ac0650c2918b6280862c8c6318c45ca45a78082169a20dc85908351a0638e89ef0d02096a0aac16502a9066641d81988db309d436c46f78aaa07522a5c9bd0a951bce38f85e50fd2088a029c12700a5032e06581d28113022404046f1856e0d2a2b7c5e70add046e0e6811a8ddf087410f855487cf22bc4bc41a187ce068232dc30307ba196c374cc050ca5120e2ec84828dcf3c9479646d583a2113436a813e85f704fc002827083570bec0d546dd9536208c50e46db889a0e8221fc9d5087d1b6632086a302711b5e13783068dab20bc410839a8d1b3bcc34646d3839a16ea368c3411c551b3e38583f48d97136c08d43f58bee0fd2035c13900d60a2a364c14b01a50f5e1eb81a08c3f21ac35f424f849e3eaa1ebc6b507ad0f8e7738ee90c3e0f8a2b0c5610d190a5614a826b1c551b1e0f488968d8b390c0d946c39f66186c7da45b990e626cc2dc41b183620bca360cddb0d111afe5448c5f15091af6778868c8d73086410d81368d6f09bc70146b584de0cda359cec91db51ac679686af9de21a3478c46ad904618fa33ac65f000a072214ace031c1a0a5470a86748d573cb42d846a996062bea352ce3f035518464f48abd0599178e0e884bb027e07a4622881d073514565ca87e90a2902ae7d980ab1f69160e370866706f90c463088b948187015c0618310858317dc09c858f02ed07ae16081ea87d717740f64157852e0fac0ab44778d4a0f92235c58308ed10fe4de8861136d0f6e2f1843e86870adc1a4433587b606d419a83431d7d03ce2358c1f01e513ee27d84e707711a961ec83348d4720542b146a1930a0e3a34fc86115211a760e6825285d72e5c58b82ea8d3738843c98e2282bb05340ae447b93b611ea34cc9dd13aa0cba34bc82f04cd154e4c285528d2b27a422540b3827e113405982c68c8f191c5cd4693920612da348c28f027110be40c842e8d1f2a6c42b8a90873b20841ce465f9c420a14711425d973611341d0825d105a19ec09f4647965e06322a6c147027d012e340825a806b00d402544dd87b60cd215fcb950b260afa1f1c8f1027d0d4641c89db0bce2cbc2f9423f86a208fa0d8c6470361023e04786470a990cd619a83e2830f023c32384dd030d0bee323808f05f5101619a840484a30cd412843db8c8e023c1ed42f98c8e023c17c41a98c8e06a21f3c647011e0f9a157c647011e0aba0dcc647037105ce323817284df023c13742f7811e191c17b41bf811e06fa005c08f001637d470541538cbe054a11fc65f047d1a3619a8f068d17023c6f94689811e37c2162c3351e11) (ReplayFast.packedGroup 6 0x9e5ce8b030325008624c8009155226f441183f300c2009c172874500ba008448188610b4e26f45548823114203942f680bf033e2cd42a981e90c661c1c01684d4809f240c21f400980ba00245ce8b03120e064a004c0091552208c1f9832b018a194c41c864b07da0d6c4f4819b02ce18bc0e98145055a1b640228b2f09ee179445e8076803b11741e14009803a27c400e8b9b0812017424c804f001218dc24f8327042e13ac273883b03ca0c541f6846f150200bc36589f513e62aa441185f707ea1c7c3b580bf005a099c2a9811a809f00745cd84091552208c02e849907e60cac062865306b60da41f68a81050a00b43a4825510761c7c2f282d902fe18bc0e981ad081a1f040b2808302aa1bc459a83b8803b017400e8b03120e15da00ec01d173610241618aa91046017424c82211736102455488230932107c0048637064e085c50e856909d611940f2816507da0d9c224814908ba013c1e9861b020a0a342a2422187e60cac062835b06d20fb4142883b05ca0b6416f882315520ab41f68369081208840b28661081a074c317817f0e92217c14b42218fd6179c554882303460ee459a85f313be273c11042df85be10245548823035a057c20681cd02ca16ec0d182c70bd20ee459a8553017a07a408442df83a618bc0bf822685b3007420482c31552208c35c862f02fe089a16bc5cb05d50b462868623027d0b3e30e898505390a9e3338a51058d01ee17d807a8547240c58589830cdd098e27f83fb06b9091e28886de846327b439641c18dca0df202ec05d16ba2e7207fc613074901765b0805c819f260c07f405d96ba0fcc18b852900ba105420b80cf03820f141f681d3153a18bc0b38b8e80bb2e3c11883170a5229e453f8a8306d229bc1f9865b018a0d6c12382310cb60c5c294865300ba2a0c53782630462196c18b85290ca601745418a6f05321f4c3db8b970cb60c5c1f980c506b60d941f683690932208c14282ad113220ec172817f0b4e18bc0e986b9028a057c09c81cd0bca0f440784263862e0fcc062835b09320fb41b48823050a0ab444c883b02fe169c31781d3035a02fc3e54247973620e4131416782fe196c1f08823044d0176294831707e603141ad8a7914fe2a0c53787bd0f7e1ee406283ed06ca0da403083170932208c142805d055a226441d817f0b4e18bc09c852f03a6021c1a5829d05d60adc4c282470d720efc59a80af0c6e0a940b3823502e1098e5cd8b2f046e0e6433d82e0846f2cbc2a942318a520cac5c7420583a21a5c09f4197962e065a0ffc0bf0add078640c85a080bb051433081d300ba16f401941d9889a288c1ce8230832f2aa42fe4195955219844fc820483272e74390836a831f2e6c0b6858082b307fc09e411b8a8e1a72082c443087a2e9a07fc97f03a215e425740f58b5e1ac47a140e590c608da004c505054e002200ec01d173a241c594801d173a1c84581837480ef133403b82ad0a321a4206bc83b0701007618b801c817723fc18d401d8a4e00745cb87d3104a2a7458b866b14361d8425a81d101ae1c2c05d40d781ca2e3c32d40bb92060dec07f8b97162e118416880bb020a035c073825f13a607840ec8b4f06ed0396072801d1206209454e8b970cd62c5c50e89bd104a00b422740e5971e209454e801d172e19ac58b8a1d0656194c1b483e108be172c016402b83261d7a013c34d10aa23ac26640258dfa0c6a00ec317003a00941f9849900c2009c5c7865b00562e3c32d8a9d004500ae13f8b9a804710245c780c307da0edc1cf81d30432057c206816501c900762938b8f004a008c16782d705e22aa40308825093200744de802b171e00741d480248057009c1c58197004310245c783ed076e0e7c430889902fe18bc07581d3039a08640af401d804a008c16782d909020b7c0ac82d705e22aa41b4801d00c2209424c865307da0fcc06283df07c2009c010846f050a0ab4131883b032e051410c8227094e04240af8169081a15e409c88b10056046c23e8165034a00bc27b85e502aa2cd42c0402187da0d9c1b48409082e134425c82a317360e8c01040018c1618242bf80f50b8a0002012c527004903de30987e10f9103965c781cd01d605fc01f8379027a02440764025862e03dc0128417032a1024030849907e61cc40138329031e03941a64195971e03dc204832b137a00945548061104a12641f98027032a0b5c17881970eba215445044af85060ae207bc0f7171d11d63bf8c390f0109fe5b0827e87170d3442a88eb11410d462d58fb28487240c340872e822f024407840f7803a0cac1c5819f00c2209424c831707e60f3454e802713860f743a28825166a0d444e88903018a25ec2f989850bd2045c2dd81a5039a052c12189b101ed0d4648180c5136626a4271897b0be607442f4814b0da50cae18b84ae8337199c5288a2081cb065c0cd82ee81c72d842e289b6803b2e3c4ed86950cb6007434a852706a22e6c204831701ca0da424c8a9d0bce1fac1c5882507e603141ad82ad050a20ec12f85f3130a2cd41dc80e313ea29fc19540e3856e0d6c41281a30b3a198407181e90d4e225a110c975130605542bc84b506fa1c14309415592ea260411081d10e3e0552131c36503a6117402e803302fe098a195c9f3052f02fc1fa42858eba04220aac0bd058e11d4016c2ad0575)) (q (ReplayFast.packedGroup 6 0x1c6417d81e702720f4414a8a1d016e0fac0b2834d17350a5650e80b708aa0fac0b28295074a0f3a1d8c489104622840cf8a1d016e0dbc5c981e70cc22cd40e886f90396181c2ef84ba874b10345cd436f8aea2e4a0f5c26f0c0d04ee59a860681f30c3453f8a6f15062e5c58b80f903d603e453f8a6f150604ea0f5c489052a1b7209dc8e502162e5c58b882316ae1f3c0f585d10e7204ec0f441eb8e322e5c0858b1716ae30dc3e787b903d6083c3348663052a07a41d2813902ee22a445785df163e17ca09dc4b9144d03e653f836f172e0c5c1868a6f14f22a0c33480f90ba207a438c82fb027503e61868a8314f229bc18b83b1172e19a407c81e8876312241d8806d09c10ec618b830d172e198c3348b1710460bec0e881cb07210dbe5cb8b170db907ae5cb83b106de1f540f5455392462e721ecc6bd0d1a19b41ec454d87ba0f322a5c0fd073b0e7431186748223011401d80430afe116a003c1330262048c08886e30c26001a1d7c87b110e2362188c311185e0eba2a3cb93155215d41bc45458942124435f453d87ba03b213cc5930ff209e228dcacb173514665ca8dbd06ae138a282c2c30d89140e4818b9889f307e4251432182c20c84145440187f22e621ffc3ff080219b476f44338cfa07fa179c64905e509e62f389db0c75081e47388e5040e09e421944f590ae1cca276c8570975139e5cb8df9042e380471b8e0d1c2a1a9433a8e2a89c7371c36044df825216ea26acb8f05ee0e52269c7ef0f9513463f587ca899727444188970898f2b1c30f44bd9c3238ba25cca5f14ca2ea213fc2bb04fd12be2ef8976894f2c0c27644498c46112224fca9b0d3d0fae4f4844d027e207c31f40e183a20fac09f40df973620bc07080df02f50f3e1d683cf0af512665ae8b9c890701c446f448182ca0de2057c7eb0bce02ba23ec70f173911862308b9a88cb1bfc5c94223827209f41114461957e08d2220cb3516520ee2012c1f1004910ee5cb87d305ad04a6094843b0882136a22fc66b06f1116e3f485ac86db1e1c1b6877e82ab15d40aa444f972a161c37281ce854727f41514245972e085c12244498a1a15340ac44438576112a191cb95158e0c42178c1d11056240c176422386460bc2037cb950446177c597868309ea01bc09f844d105e292201ac31f006910fe20b81d2887b23a426f44318ae216140bb441d818a03aa1fdc59104c10f8659483e087f321a438c43f5973a1c6c15e43e1920e27c435442698fd21f2a052cb9904ca09bc134408f811e2e4a04dc0a501361dfa16fc1390b1a116a16cc0c702fa36a2157caab08f9099e1ee8266847b0b7c5cc40cf819e2e4a03cc70100f1065611e8194850b00f416c420b87e6277441c820a826f04dc5c74225855e0a12015c02b04490f6e3b08b9287ab01943a942078222081a178c9ed05e104164818104853f102414f43d18e762e621dbc6a117310ea63a08b98874b242424143a389f22e72151c9050d4508763378b9882d7104410e816a842b0a8c5cc4089842a02221cfc90907b503060fc80c0873b004c008815887332a6c16940e982fe03a21c5cabd0d1d0dde55e875886eb1c8c15b8ae506c10db63918b3515d20ed20e3c5eb038d0dae5858b1117510d8e41181a2869f14440c541d9953a076212cc25917350d361908388865719cc2694329920610fa172c2e517350bee270806709110bde096863a826f11742ab813685cb0b9424f42d785ae2e5a12cc9ff157e0962178c8170ac50bb64e8825e85d707dc0ac426d82da0a9413642e18fc61fc418d42df8636195216cc67f0995046e08d8b9c8477208c54d823a8587380470d850285632e6c565872a855b03341e042ab85620b0214ac6a717250a1632482ff1b8e1b0470182f70da2065213fca9d150d09be049809b071d099e4e4873c8277198c09d42438a7a10ba11ec2f90e7d089609b84350c5d088669c85310351081e3cb843281ff2e4c11580ff0c26185a07fcb93045603fa0fcc3e1171d06b64ea86f482b337446e98b9306ae2e541038158835720e4343419b9a4e2e3c69c85310341065632482ff1b8e1b04179826f052a37e45cb82f903561a141ea41938af2156a0b3c0af0979002618b800882af1f84003415595521d2208dc50103f1041642a854a80bb149c195402d83961b62004ca9d00122e5c0168b9d0e2e1f4c1768b170cd601744f885cf06c500b654e8105005a00243858b96805b00245cb87d300ba0bac2e5802d0ad60aea016c009172e1f4c1758b8f0b96017432d852707e61074411835b0059041654e8009172e2c5c3358823143901de5ce8b2906d900260048b9d160601744838192809f2a744f482a680470944203400980122e3a010c51b02ad0026004865b13a2013c0118b2f0d020024010865b120620e427b825f0be6195c2f4865b00c201744db83f3126a04640d2823c809f002432d80230d0218242e2824280472e6c0118008804f0aac1ae40238cb6018424c852707ba0fcc1e68a9d00460b941a7834c80430024027865a80132e3c004805d173a2c0c48381928013149c5548009137a208c072805d1206008420980270042104c0048aa9137a208c0728409173620e41fc8aa9137a208c07286810272274427b4027973a2c0c0ca83630e52089413e843080430024481805d004e0024010827f1735) (q (ReplayFast.packedGroup 6 0xc06044830088f32a8423c456990ae04fc0f4848c87931ba41e4452b939614aa25dc251081505560fc83dd02a910f621e84ba8ac717944b8417b905a238c0bd45619d7e3b4c19887128a1b164c36f43d79c1a0f5a1d0c50d0c460e82124c9f30491157e4f4832483c30aec0f04555958e1afa26ec6ed0dbd1176769873508b912967648edb0ac1123e19884dc88bf012402683e288bb0cc438843d982a2297c22e43a1891e0562038cb9917261f4c54e866b096a2c5c1d08b171046117a036c07100da225a1adc85b06b50e862e5838f130212921c7c5cb12120e3a0c6c3d91e3102c65cd8839157a0e84058818c83b327a40ec447d973a1024293847c8a9b3c4438844498d7a11222a1ca9b05762a1a013c4fd07ee009a229c73508a5046e763811a8a3b1adc36b44d79736135c36d447788ee071208dc4450235137e5588a9715110bfe7638371088a0bfa25fc90715f5122e2a68f9488a71c442a18452811b0234135863483272e4c55485db0a22064c09f4117971e049408b430b861603c418e817f0e910d761ae8df905851076763841c80c3018c030437d9726144409f857906f906265c987d30311119e0fc83c4860b3b24182401d861a0f74293801c88bb297409f43e1861a1d0a1d5cfb314ce3ed21ccc0890a3236aa187c3570e2a1ad2184cdbd08cd0bfe7a38f3102371c44229866d1db5014e1f980528147230445a88a081130bfc36086890bfe0bca040c5e7097d00de1868309061e1bbc2aa81d308ba157c04085390a4614741d58089172e158c01b80a313ea27cc36740a3861a020429c8398806f2e5c5cd80a3173216ec26f870b006e104c1928b92806f2e6c280826d064e122c26d803707c2046a2b1c85b061a020429c8b95158e1afa044c555061e074c044408181022e4a046cb97068218d2040c30d06da155418781d30ac60c3c0e9855f1736140437782bd0aaa0adc33587d30e1602340404563972e02222afc30d13d22af43a8455b8dae18d4206855784d612022a6c5af0b6e3d0a29fcda902e514ae4dd89b68a0b17742fa44e597322c5c1c8406180c20a2a1b9c9830dda0dca1d2cb9315520e92265c1d10c9d12fe4ed85f2892f0bcc35a43a58aea0e92241c823137a228207cc9d101f10e1e3ce83868903383435a446d8fd21df2121c243027105ce0b986c10d1217fc38a446786de371c34485191b561c52231cb931b520d5c3a5445f972617e42d084558aea0aea1bdc1bf06f5114e77b868a88933bdc38142c59dee0b121ffc5c707fd11162e38ee08873157c1ff441d8abe3b820d9ce2d0365103671686a485b30b6470243cf85b2381a005c2d90015031e0638e048763031c7034307818e002a047c08f060d0cde04783368603023c70142ff8c920c0216fc64905fd05ce0b9830082632aa41e7411380b60ec2087c113021e04c410788550999061638f871d030908962fb82de832b08940ca4285808e0a120a6c19102990c461888b9486070c0c2a6432182d20c821f3c91709950bc603282f0871727a41c540d18bc21c7c21c403581a200d2151c85f054508c64828230879f19ac2268823162e289a1d8c5110cca1aea1d2cb930fa6117a1bdc3ef0a0a05e2166cac705990dbe0b982fe86db2d744f8832486bb38341a084bc86ab0b646fc800b1c0a0fba1a9c00917250be617c874c869b18645c9431d886e0e5214ac20f17522ad446f425d972e09c412240078fc6001a113c3dd061a0f12080c101097d081e5ae89eb157a215c54d8a9083d70c340ea41e7892e0d720adcb95159606120a6c14d02b6105c1c4417782fe0de20b8c7c9184e1f2a06dc9ed085e036c27241018906235207cc8550e6502de20e8b8e81533ecc7da8a69088a11245c940a782c205a43234085816e1cf2035c0f9061a208c18b8467063e0c745378a79150614ac5ae8b57169a2e7435c806b056e2c2c0db83bf03a60da438c8145010a029c4718101169a01ac5858317061a2d5c5418a7914de29fc2338b5d173a03e418e831f0d7214ac15b83bf036e0da438c81d3028a029c10788e3010a2cd444289370c0e179409c87e10bbe09740b888a9015105c65378a79150605dc16487b909021032080c899020215d45c9410182720a3c10788e711ca2e4c30986670df60dea054c8af12f5029e59a882311420bec49b81390bca181a042c8e90e1901ae5ae80f9061a0c5c2368467063e0c7453f8a6f14f22a0c29581e7061a23a407c831d063e2d745ce86b90a56119c5a68b5716c2208c2368a7f14de2a0c38c806b0f761efc053871911d22e7435c8823166a02dc0f481d1010a2e3c0f58369143a02a40b2813906de089c0bb89c91152177c59a810102c20e2429f8972820318b4103836c814f0ed40e98369028a02dc0f481d10e7a09bc1e88885027205dc45483e680d7208c53f8a6f016e29fc36e830d03d214ac18f80f9063a119c5ae8b9d0d7223a40e88b8f15061c645a68b57104611b453f8a6f14f205940358165063a0c7c5ae8b9d0d722d345ab846d08c6119c53f8a83166a029c316816107121b22053c2070bbe181c3c087830b4624240b080a7034a1ef409c817100c6114c5c9406b876a074c1b48145071209bc1e8873d144a058430388850202083c035840d06a901ae09c8b9506a61f8c03541e78912208c5ce86b90762074c1b481451726) (ReplayFast.packedGroup 6 0x2e2176c9b3136a112c5c9425b972a2b1c2b84243973226bc00041c39366074c5cc8145085e15fa0b7c6090c160aea05ecb991e1e0cfc0e140b9935e2e4c06b8b98816b05bc5ce4069972a1fa433b80bd08ea02e405a83ad14da286a00ccb990032261c1a48394800326cc54d8483134a170c03489b50c120aec00088a7093d00064d286091366170c03482bb10462a6c23980010cba144c4c282ec81af18243058b9b00e22e5c20485270a5a067c59a89b3134a26a412186090c1626cc4da844309422a7415d8b9b00e22e5c20485270a5a067c59a89a908b22ac41fc857f017e0cac330825b096e0b1c0b08049096a0a643e887d90c060c6c1c280d704bd090e15d852717361024239857b06ea0aec121832b096d15ee27484b68a5b2c0c594852c885b0b6429c82c2813f0adc216809f043915ae3918268893b3c3c3628ed306621272296c7210a590d0e2b5834307e90d6e244835b112d152e48489050a67155c01e85258c82089223fc3691206128a219c0470865089623f82248a3720c404041ad8bce06b42ea8976889b07440bf858280f711345cb82a700f60b1a11ac4130812146c11a4521872e0adc33883b889ff216c03585b289732e6c7d08293040e0672253c4a709d20adc20f83b9166a179c33b80bd0eaa1dfa1c3c44d0a2204fc33c8386813b19840e5409b813616142ef809c839f2e54372806d039d09de3e88192836737e46d4817d17260d5c27181b305e614720d9cdf905b236a40be8b9306ae138c1618b9705e606ca11bc9c506d508be2cd81d1172a20e4341823704be08bc22b89cd13b209da224c8e3116222ac45b825f130a0b221fbc17f016d079e29383f709fe079a0e4c1c90a1d11160b98b951b7a0d5c22442eb818e0b0c25e82eb09c502160fc808517310f6655c8aa507b102164118084868337e41b780c706120b0c6de8b95172e2e4c6d483570e2a1622183c30705ce0d046fc80c686e714c469c808f00e1067632c819c861f114c336871084c7148424a8262847b36f41878b94833b1114283819c82a3208c481885513a2085431c820f047a25fc1b98ab91546054425c8732833b16540ce41e1962e07820cec22d02a7067429481528a0b149c181438186760cf41c044cf8a0a14ca13bc5e3027e133c4e38276876f0edc27a44ab93ba2744113447b972a164c255847a8a2f026407444b190561492255cb950ff21dec28b406f972a2b2c4f4806e861f2e4c6d4830e894b274434943bd972a1b941de4195868e3c3c22986b30d5e0652247cb950ff2166c2a544058156101222fc5790e8d115e468857a878f234422b42919e1e046c2878f0f173213141e3845f052112065c985790dca12c40e044498e2a02320e0cb930af20702117cb950fce08ba1cec635073a0232005c2d9001510361e7800a87e314e41e743058a7e0f3a046c51d011a1204206410186e2040217fc6590c6a0bfa080c2e9095502c60588100831b0c140c643bb9da61292162c6450a1e112418082c5068e3c44210833f091d0b1635782c507760fc22abc2bb0aad16567db82f4858b3c9416245898a3a06ca2abc0bf0aad0fc61a3842107e112761f78711098a0dc417486b30d5e3cb42d8824f084a095c24e819c8ab7196420544ab849e109412b8153093b08b425582fc891f13141f8c25706e2067432c840b0459065679683f106e219642b78257033a08b417e855b0a0d061e0ca82f91d92061a11fcfbd047d0bf67de82fc85eb3ef417a44459f7608fa205cfbb05f9101e7cb8fa687df3b2422242579f86095a180c74f07dd0b1616283ee84a309441f742898e9e101a0efc74f08150696180828880c706940ef8062866b0cd4247447988f22e4a189cb550625009e24e802686f70dec2154313958a0c4a2c2c9030c9510167dd84048af7233c14545578aae04e222ccb5713b21162270c85711ce2ac4270455b8b6e16c22abc67d04b515561fe80490aed152e1de81d08a47177c3c785a289e327d454343bb8dce0fc20f8c65d048506866fc8da91c1a0cdc5c98b970a9606820dcc1f10635023e6fc8da9011238045c9808f03722e5c31a81f71bf22e5c2ad863509e20e820e4c1c90c69018e03183ba892f36f424b8b948917215c2aa418581b6061223bc5b109163e542918fa708460cc423b4185972a1fa44f4818500dd06ce3ab85570365125e5c98da906ae125a252c4a51e31101620285228aef37e4054854f0d6a13c407e448b9f760a4c2454571953a2a42247ced3091d15be20c842505263e8a1ccc2df073110f64ed843c8abb34e4298808e8a7336a404442fd9f860bf2291c2f50a45101605585b7080912ae7c8850688ab2e4c2d08455095513ce42b84f28a4708fc29141c387ca070a245cfa31f7a3e9c24544598fda1162029c0c500a5148e116819c88bf3cb422f86ae869b05cc6d440259726033c3328025069910ae76983310805070e7a181c2884710ac7dc44198b2a108a1f8cf331e910fbe7988418878f3cc47a44307860e0fc2173c30707dd002e00583ee837f06fc1f742579fde0b9a11fcfef04ad08b67f7823e84030804116855c86bf02641af438f83f214e44d183c686e725fc1b9411380ca044a08ac38f1731009e2918026821f0454087428580860a120a6c2190299023e180808e85e30154178456b8a7217c2229c45308b9))))) (q (q (q (ReplayFast.packedGroup 6 0x61c6df837d14260b32105cb1708a9081e693833683cf01c45cb8125018a16d20f0cb9704822fb4125416d823612ea0a6c9091bf20234068865082232d84088411d96c2131a02bc9dd13b601461528071172e085c01580c500a20aa40f340519736047420480b50a0212440b6858109d6167c094825300a2015c09e814d026d04ce1448301067e153207acda917260224179813281a7034c2db80f48357165c13741918bce276c26a41818bde09ba0bdcb61020a2e6209dc24f07ca071405340db96c204145cc40cb93062c7c30340c98532134a015c02b1725029e20381ab1f22108c17a402b80e22e5c554820b014e086410d868100562e62053cb99040e029c02784f303a205ec2ef8568814f081c06d80a70416078406488231072149c5c789090276199c27981d102f6032c4bc413b8a4e24244118aa910722e3c02784f313d207440c08979019503263408138805720e410381e10a4e2e3c41180db027213dc06289dd01920b8c1b284a90055032e4ee80c9051e032c17140a7840e07840a28191082e2e6441180db039604e402784f313d2029c0e8838902f6059409f81a30bb204ec04a420b89fe2e62103cb8f04b6030e2938b8f00e22e5c061820a83c32e3c12d826110b205040388b97171e0fb421f825703a62e644118a9b157a0ddc4f480a7169a2d5c1c48b9302ca00242a38103040e078417d4261971e149c1bb80671731082e1f0865b04ae001a033cabd15360f8442c806b065e0f2c105843700ce1d220f0c7d1041d04ce24d839c814f27a4053412386b62e3a07bc133024603da022c041008a07820d5c2610355067e130819e85c726f4233409b81362e62042c3dd01090b8623f85be858b00f42194127824e2e3a025c9ef009509362c2824d1739001e0038b8e84c70aa41314037806e2e3a15ec21703d613ea14dc40f171d0a561b4855285072324465828a838f22d422440d785e21fa44bf8983130a07440e3831108622ae4309817101ae02fa117cb950fd208ba03cc079139a0a0a13bc001020909d60c682c684532e3c062421f843e054e2108711033e13140a983710ab608a2137c421033e102c130c22902a5095e10c81d283f70da42a941f583f6179c1b48b93173200245ca850903ea17cc4bb85111192123a121cf91058e067211fc9dd134e0f120fdc1fb061a2e645c98009172a1fa41ee84990ca600043e0423580e20d52116c0711bf20b62114c1eb0459001e0f58006840f07ac00341f183d6081a0cec1eb033907960f5849c832b07ac0ca41e383d61012080c1eb020106ae0f5823e833f07ac12b418983d60b120a8c1eb08ed04de0f5847c821b0db45ce40f983d60fd2074c1eb074502d60f58636816307ac19c409f83d6078a04bc1eb033d02560f583be811707ac1dc407f93e22e72010c1eb03c900365c98b9506ae36a40be85191b7a38dc179808c800f2e7400680070a4e0bb45cc83691726215c256888710ae20e402780b50485001e5ce8527001a0c340038b9507da01c45cb802107ba2e6c204851f08e20ccc5ce8b9b081201c45cb83a3003b01c45cb802709b602da006cb9d0a4e096c1f0400797262e74293800705da01fc15b8087001a2b1c5cc801d12160f82006c007173a01fc04385271732003448583e0801b001c03f8b9d172e2aa42938b991046021c00682ed056e022c43d8895110e08a44188095130a0f441718397076a0d9404b829906f2198409c8591158e0eba04bc137028a04e42c88ac7075d0256114882b1552160c243813e811703345ce8b99104613bc0c985110a920994554852705da022c567829905da0f7406280e90b0613d2045c7d90fa22e644bf89830c26083c55c83d9009a13d2043c2b700022e6448189bd020a027c0668b4f16b209dc0a8401d83120eda003c007173a105420b84c3003a096a003cb9d08122e6c5658415082e104c29382ed046a20e4130858b010e0da426b8b99163a2cac0e88b9302f607b409f826f012a025c05a8b11000e21ec4e28294810f2e7400e82bd01f2140c04f407f973a149c1df836105da2b1c5ce8b9906d22cd442b8493096201fc28087e9096e021c38f85e502cd021e33b805b0fd2021c2c882471725021e5cc82bb03e101fe42b8b99166a2e6c41c84ad07f606ac058897b1102221c4738275010e01fc0458a7f0ab21f0414d810d05c10bb606284aa85c72cd425742cf88a22e4a163cf25067e1aaa0f5cb990e422ca45818b5d13e212fa064c9dd13a20cba007c7e90f8100365c7800d001e03240f542a7918a132a142c9e9054d096e0008b9916c20412121caa903d2117c36a42319726175c067420789f6190a000c60b000202fc1fc8b98838f0d3c5ca40d78ece1da41f340cd9732260417140b5859e2e62000c0b5135e00045cc40b5816a03345948b9c819b182c30482bb136618245c989b50c16110c2508a9d038e02d40388b971732090c59a89af019a035c1038b9b07ba0514330837f03a60b1c0b080390b3e0e0c07584470399081e1fc857e838f2e4c4d980b500e22e5c304860b1732090c2938b35040e08c40e3819f0afe2e541b28367028a1d8a121c409165e2e6a093c1270ac9071e11881390cc20a120e1c427038d05be37286e10ba502e60938566816b090c4da816f172626cc12d89b5135e182430580b502de030c1768abd0386) (ReplayFast.packedGroup 6 0x349c16f839905d61b142b084c506e219642128323158e215c1fc809d04420afc21e854b044a17dc38f8142813b19646fc8e0d09360cfc5cb8f25073a143c35782c71e5a06742bb815080fb2e6401580f880eb01f403a4073904601cc5ca8b93032614442bc81cf0fb21f441c687f111fa05d447f836b13060d2203ac075024501be5c987d30325005e047850e8027113c070400d81da2e3c006865b001a03b42938b8f07c20a54072800d000e01c45cb806f1f46149c5c782ed01da3c3c5cc8f4f018a02740a08f2500e236f46fc82d91da6005c00986c3172a16dc71b8b931b5214e428a837b0586008c36280d11bf22e5c10b8e0d093636a45c98dbd1c6e0bcc1ce40d188a613141b882e908423e441ab80711c6e067416383f910ae2b1c24984ed0aae139c2e483bb01a2066a037c00d01ca2e540378b8f001a03b432d406f80e2001c5cb8723042e1fa4037406b9f461084121400d81ca2e6454d8b9501da2e3c158840901f6107c00680c501de03942048b99172a149c0388b97042e0c54035400d9c6e3afc072801717320e6420681af079e03b408282c30d8a10e478780130d863d3c2db83311f4600340728a9b01da03ba006ced30ac219140ef8f251f2213141a383710842067416386af0a1e0032082cdf900e103ee072801717320e641e78a9b00261b0c0768e371c1a3e4407c835d1f461b140778e371d7e039420681af08723c3c5cc8b9501da3d3c2db83311da601c42b086451bf2077c24d83471e4a108426283711da63afc1988005033a0b1c35788570926072207ccb9515960612077cb950fd22e644118527171e0c5c42b80c500ba0fcc14a82e3038e2282072c02b1736102424880e5005307cc014832681cb2e640768b9301ca13cc06140e580e22e5c79280130b6e3c3c6fc8da902fa031c71b80ef01120dec01182c30d8a383424d80ed1e9e19d431a845d098a0dc417480ef1da600ac7928fa31e1e03b47a783310a4e030c75f850f0d5e3cb47c880e481df2e640048b9281db2e3c000817a81cf2e3c12d40e58026196421281e2810b00045b0810480d727a441c8b99171e2a6c42b8493071613a4356808500d608fc518820c819f05fc07740c195420fdc24440a1937a208c554868101ca088a04fc29904d1027610c821b0ded01e603c8b610c16182415d8a9b05a501e65b081051731013617b80b6804b0cfc25d4011972604340088611173500465c98a9d1732208c03c8b57169a027414a80110fa62c5c22a85cb004a1392008ce371b5205f46fc80c701420b0c362804d17262e64279807916c23d3c7c88f25009a3c3c2db8ebf1c6e36a40be8df9018e06fc0d7843900460d1c5cb86111f4607dc5c981470022153c137865906e2131408d863509ce126c7068501013d02866d48088813f09cc050409d9e4a01e45b08f4f0a52013471b86111f462e644118ebf03ee3e446d4817d1726051c008809d0e46027c10b8e0d060e06bc0608df9018e12f43628439019e02745cc88230e46027c0768219043601e45b0852906320f041f940cf9da613cc198854f0112139c0c440c180f22d345ab8b9910462e4c54e87d3162e11540128114813f2e4c08b8b98813b02741fc8b98813b01e42948b9910462e4c07c82b7013e03b45c98a9d17322e3c048809d053203045c781248183215c185409f972e1f4c1d2863d05ae115204ec04d00f214a47878e371d7e36a40be80f9056e02241d882e7035e03b47928b611e9e2d345ab86111f462e6441181f717262a747c885b7028e0f6c067809f0a5203e45cc8823171e29f40608865013a068a060c1eb0685027e23c854f027e0304209809f1c1a0d74362843900e2008c6fc834709360bfc13740c1856e2e644118a9d03461ab433080fb01ce227426685750182072c12f4117972e10ec3e9820a81db2e3c06240a1811202841368b951b7a0d5c179851c80f301e45c982490c52106c14b4079809a38dc75f8da902fa34e40b983b105ce06bc03c8f4f0c223e8c7c88b93026a16dc0a38b9909e60cc42a78d27034a01c4362808f1e4a10e420e8133068e09bc32c8371098a046c7874079809a2e645c78071049626f45cb823b02fe031415a8116809b2e4c54e8b99171e01c45cb8091009a34e41ee8125018a03b41fc80b702fe05dc33085f705561c7c268404d80e201e471b804c80f336a40be8173076237e41618e370d89013602686111f4501365c78241009a3d3c5b08253056a079a026c07103ee061c7878d271bf238345cb8273042e2e3c0488f911e4a16dc6d4817d02e60ec4173817907fe008c1a38b93026a051c08e8f911e4a16dc6d4817d02e60ec4173817907fe008c1a38b93153a04d40a38623040e36fc17c83ef061e13140d5835107562e4c2bc804d153a051c5cc885703d211643a389c7138a01e43ad411d8a9e09bc32c8371098a117418783ef04ae047432d4257971e2e646df82f905a20bc432d42539e9e2d84125cb930c1618244d9827e848304d40388d27011d081e02a8b930382064c14c855083ef1a6c0fb8b96830f3c3c7928da9026a16dc0c38371098a0c3c1f780fd00e237e410341879f223c942db8da902fa05cc1d882e702f20ffc011834717262a7409a814700222e6432c826f0ade3ecc7da850b015202ac0cf8a6907c615e417e85f90a0e37e416386af1a4e)) (q (ReplayFast.packedGroup 6 0xbcc04e4063801e2e545cc80091725018612d8b8e8097003c5ca8b8f04b6030a007c07d016e2e640078b35165e01c45cb8b9b0812149c04b822903f60c5c3f48b8f01ce011c0b08535068a089c1e281f9038e0422023c7e908ae0a0c0c5825f173218844c285111725003e0078b9700e1003e5c9807d016e2e640078b9b062e149c5c780c507e6093434187e9008e02dc03e87e9078d011e0b78abf0759003e5cc807d171e003c3798b93008e012c5cc800f0de602dc1518061171e00040a08b6108b501860e9814502b5011e02385050141012e5c9800f0de601840a0804b17320a8c007404b827202fc025406180fa2e3c32d8b990a4e0c5c11483f305c62e4c550800f03a605141518b930de61a0c3f481390aea0a14411809b0d8d011e03e8b8f00b9003e293807d062e2e4c5508b9907e62e3c06282e3049a02dc05780631726003c01e8043008e155a007c0610b9a37e45c7807d062e02dc5cc852700d203141f9824d172602bc1718d390fd2020c32d80010b720c4c5b08111042a038c3e2800f0a561f64309856d0c1a2acc15d83ad08d61d9c153408397320cfc7928f0f1c6e02dc6d48b93088a0c14184835d0d8a383411e80fd07de0c3c2628b8f0a623e8c75f818d1e5a1cdc05340638e16120429180f280c32e6419f8f0f1e4a38dc05b8dbd00d234e4182830906ba1b147068da9172637e4222823d171e003403e85311f46073403080630cfa149c1f98317171e0314171824d0c2a0294320885f10ca2a0c041845a814b149c1f98317171e0314171824d103a185404c8aa111c6033a031c1a701fa0fbc18784c500c62e3c042865a80c73afc06880a7031a070a030cb8f001a07345cc80b7172601f418b8527018a0fcc1268aa1015e0b8c3f480bd0bd2177c05c811f024204f4030806301222acc5628a7b0dca1b8c28880bb014a207406788f706d502f60e680c50fd211b438f871d0c8202ec30340a797320cfc7928f0f1c6e02dc2228dbd060a0c241ae86c507de0c3c2628e0d06de0c1c0de83ff00460ba45c78ebf031a3cb406883e5017a093c21280a7038a02147a740d19d7e0d5c7068e371a4e06d2067c8a111460f7406740bb972626144c081d10a22000c2608579027a123415c80910a7902be5c987e90cee1b840c5406980d207ec16285e700fa149c2048b99016e1fa45c780af0e461c7c06880bb01ae07e4320847301b210242938a75094e074430340d981b202b439284a681b3074430340d780fa01a429380b7045207ec18b8b99035a26144c0897f13062e4c288848f17262acc5628613032503464ed81f4815f02dc034807d17322e3c05780d107ba07e406b80dd058a179c07086250bee03642f940e18fd22a0c3e040dd8176095206bc5e7015e01a40fd8b9903a2181a068c22903f60c5c2938b8f079206b4000832d172626c45ac80d681772a845c9406981760b142f3807d062e149c2048b99016e2e3c38f837500ba0f34181890303f22e4c13e8823154201a439e40bb815e2e642f3807d062e2e3c29386990be61fa402e83cd0606240c0b8832d03f22e4c284897702ce1f440858a6f13622d6405d80dc816f2e6403e8009172501f60388b970a4e01f45cd840901a2025c59a80b717262e643f4885701c2276c20d82c50a3602fc0ff81cb015e1b3426c40e197320cfc79280b7171e096c0618f0f1c6e01c46fc8da902fa031c69c817306ba1b142b084c51da60cc470683071d7e06bc20180231e9e0dc4174807d0a4e215c5c98fa3104612cc693865106e6143c35782c7049e10947c8809c81a32e6419f8f0f1e4a3b4c05b8b8f04b6030c1988e371c1a36a40be83071d7e06bc201802300e237e40638b931e9e01f47d1852710ae034442b81fb17322e4c2f380cb1732164c1f4841b13b62b1c22c83f90b4a155c05f88e50c02184c13440d19a7205cc1ae86c50ac213141b882e9104612cc693865106e6143c35782c7049e10947c8809c816f2e6419f8f251c6e36f40068e0d00e237e45cb8da902fa0bac3628ed31e1e03440038b930a32038422984c505b20dec01183570432149c5c782ed061a0f74062807d1f46349c24b80b700023d3c0ea83c3044e0dc401c81fb05d203ac31081a701fa14c40938125020e0eec3618d39058e108407240b7971e031406883dd000e1c8c04f8b930ad61f443ec87e90f8214545cc8823155202dc42a89bd120608545ac820f01ae228c28b829c816f2e6419f8f251c6e36f40068e0d00e237e45cb8da902fa0bac3628ed31e1e03445c9851901c2114c26282d906f6008c24b8b8f018a0f74093865f01fa0eec796873705d20d5c7a780711bf23834693849717320cfc7928e371b7a00345cb8da902fa0bac3628ed31e1e114c262837101a2001c10c8527171e0bb418683dd00fa3e8c5cd81d50786089c01c81fb016e03ac3108421034e03f42988107077634e416380e5866a04ea070cdf91c1a2e5c71b80f4816f2e3c1ee800d1f663ed422381cd016d03463f48b8f01c21c8c5c980d115522e644118855137a09dc10a8171021e120c5ac88e50c2503467a780d081c301f45cd840901a22e644118527171e3d3c42a8b93010e12cc28a8441094903467c88b99067e3c3c7928ed3066238dc0388df91b7a002c75f81af0806008c03e8fa3172e1fa4706800d0a4e2e3c1a38b930a2a) (ReplayFast.packedGroup 6 0x8b416186c50ac200941a38dbf1f463c9419f84c506e2196413784250152067c17e8507058e1abc287808d1b5206c2003c41300020b34003400980020b32003c001173201c40018b9b171e01e40038529067e0a6c20881d500720f7479283c51f223e8c7878df91da63d3c71b8dbf045a36a40068da900e22e5c1358df91c6e18d40048d270ab90036006853f06f60b0c00580230d8a02a41988531032a349c17c400d9a720022005c00117320cfc7928f0f00e237e403c8f4f1c6e0dec16180230d8a0d1c22e8180801301c45cb810701d5001e209800115360b4a001c6110003002423480011732003c0388b97042e001c001802b172a2b2c42b8493005a07ec1178b92800700040078071172e085c00383311d7e2e6419f8f0f1bf23b4c79280090a4e38dc5c78b9b1f4602d40108315056e3e441f68b951b7a2e4c6d480870366002c1ab817d1e9e05e421585610a320bcc01184c5011a0d1c1b8850f0cb21abc2798401084a3cb403581510a9e066c1e885328003000c0fd800f00022e6c28085270812025c5cb8070800701c45cb800f001a0054009800304e200240008b9b0a02149c204809707da2e545c98317153a02d415b8b99042e2e3c06283f30092208c1718549040d00560008b9b0812149c007850100e22e5c004809717262a741f68b95016a0adc5cc800d171e052c2ed8583053205fc06281cd01d603c40fc88230a91004e5cc81d1171e003c0008b9b00e22e5c05a82b706920c5c10e83c8800300d45cc81fb1726006c0008017172a0c5c007800d171e004c02983c90cb62aa400f8015056e2c5c12e40159732208c0fc8b93171e0d2406684ef0696074403781930132005414c81e08027005c5ca8b93006a07ec3f78b990032016c02f89db002500665c98017172a1fbc2278b9900320adc0ec4019802e2e545c9803503f600243f7844f0062003c5cb82171732006c5c78245002a081459a801880632e641cf83a9006100d60008b8f00b900c65c983a5042604c200dc01b172e05945cc8b1710462a6c2fd401b93d2006a017c17d09c638dc179808c8037003c5cc8165003602d41b18b928037005c1588b94803311a404a401786a62e6200ac0650cce0e1a000cb8f0002036a004c00f0a4e2e6400d8b9b0812140400a8071031e183c5cb80b5012e13ac1b2800900362e6c2048527001e140400a8071172e025c1b28367016a0adc5cc8217062a183c41d818f171e216c186831f074e052402b80511536208c2be8b930966133a004c51f005e003c0388b97042e00345c98009000e066415782d505dd00565cc801b1736003c0258b950812149c10b8315002e00543f78593158e02b423d401780362e6c007804b15362e6400a84090a4e140410b800d000609c402a804910462e543f7831517260ef40c982070fb21f442cc8520802b2e3c062801b1736003c02580b5056e10242938b99042e0c545ca800d10462a6c00a816b02be05941198239039a070418e80f1089a099200ac01b1736003c0258a9b17322e3c06280b5056e10242938217062a2e540068137006a005c0a5813d0122005400c82990bb5005e007804b042e006c5cd8137006a38dc0388df905b234e418482c30d8a3e445cc833f1e1e3c9400b804b001e003410b801b173604dc01a82710812149c280809706ce10d454d8b9910462e3c06280b5056e0c545ca83f305c600c200bc00706f6158401184c50376003c10b80071d7e0cc47698b8f0a6234e45cc8b951e1e38dc42b808509263d3c055837100d6349c00b86ae80972e5c038401b80562e5400d8409056100c6132854909de081c0e8401b9732006c0078071172e085c003802b172a2b2c42b8493005a07ec1178b92805b00ac5ca838b171e2e64042800f042e20e429381b7012e00840338031166a0964016401b9732006c0048b928037006c5ca83170a4e2afc0078071172e085c5cc88231536012c5c780c48097013c02585271732208c54d804f172a1fbc4f4831707e6093402c858d0c56189c01681ed0cfe26144c080b3075901665cc82a3172a1fbc0f785251725013e1948b95171e161c1f9865b00ea18c2025cb991212208c4f4800f0a4e00c415b841f012a118459a82050a12037c4ee82e3051d00c65cc890913d213a41e883ea803727a45c7800f00a6006c06d865b15362e644118317079207e429380c507e609340308b930012065c027801f03a20d241c982b7012a01ec59a80930c0d006e1f98b8f018a0c5c2938001055a0f4c1e483df00e22e5c00d846f00962e645c780010cb60a4c7c88e371d7e34e41b78df9018e0b9c0d78aab062e0f247a78527018a0fcc126833f1e1e3c940078031172636a46e88009088a013c6de834107fe05b408d8347098a0dc420c801f03a20d2420f84b9033609d2025c527001e0af413183f3171e03140308053001a012a00fc82303f2012402a806d00e5006e5c7800f00a600341388527057a01841f980c5092a121418b805d07920f4c1ef8ba703e2136c097828d05420164159813d03a6007c00d838880c3003c10b8b9700e1012e5d381f1025e016409e815d03a5003e0078b95173201847a78e37046a012c75f81af00e237e46df85271e1e018c769802b066210b47d184030d8a1584792833f04a213141b882e9172636a427983311d7e3e4432c856f0112))) (q (q (ReplayFast.packedGroup 6 0x5c432803b0aea010401e82c0802f34e4047811b098a0034163818d033606841728158801714a40008141000601e45c781d30a760fca004c00117322a6c43285750912000c45a8a88800f00043088b9b000e1fa427e8c0b166a000c03c8b99171e2b1c24582cd018a14a44fa83f3001207ec0e582e1049a0e3c0b1859107be042445588b111c602042f985e90bbe046408f82c903b604a41c040098006001c59a80010c222e6c5cc83f3059a27d42458b4d0a522e3c0628459158e0fe442b87e91816208c54d80790022006427c82e306ce0c6400483210702002c00b8b9903a213cc5c940178c0e177c2f281e9070a04e444e8573096e231400b4019958e215c0848473115622c445b88e5096e097c33b898309b9005e2f2895f02720e6c2b9813e80171fa433b806500b6091c5c94009958e232c2c888d10ac61322003c001059a27d424585290c222e6c563829f1732000c5c787e9018a0fcc00d80010c222e6c563829f091614a40388b97012e0d9c0fd80070002349c5c782cd13ea2e641fc8e370012215c54d8b8f018a2e6471b80710bca1c7c69387e907f22e4c6d4846306ae0dcc0a685930016276c04c82f701920c2a004c1391726106c1b94007971e03145ab8b4d1e1e215c00184291c6e3afc1f88017035e2e6419f8f25153601e47a783f3000e2e6c001800100f22e645c7814103a605a45c9801902aa0f22003c4c90bca00740008b9912122e3c062848b0a5218445cd8ac7053e0b3442b83f110462a6c00180790022001c0048a0f04ce0f44251838503d2060c44e816102fe011c14381d703ba05a419d803303a5007606586c5083a10e408d8133098a0dc4174801d04320c641718b93021222ac45888e711ca097c309822b0461006e00d858b1196164446881cb04be074433b8046803b025c0fd8f0f17320cfc0458f91056e0f4400a401b8516058400c824d05c6071c0844019867a0cec1d9400d800201e47a7837105d2093c7c885070019005e0df80711bf1005600086111f46000c03c8f4f00220ff410f4013800201e47a780a90662054a007cebf0a1e3c9400086111f4601e47a78f0f0522165c00086111f46000c03c8f4f04de00347d98fb50a16141c29b80d28013197454d8b9908c60b0c5c98df90fa601140898b170e4e14bc1ea40079732208c54d800717322c5c50d866b1725001e6fc82c308c5000e5c98071172e00045cc8b8f00121fac0018529064a18a400389f3052e17dc627803b0b1e0554160817f13b6179c0264003801200045cc845907f2276c2f38003158e164c003800b04f2215c20d854b09c2169405f80cb11ca03541344003800636fc1798da88017181430085568007003c5cc833f1e4a3c3c29c80711bf238dc16f80c706f6000c1ae86c5172e383424d839d08ba12ec00080791e9e13141b882e9001609bc7c88658801f004c7d1400b9e1e14e40388df91c6e031c1bd800306ba1b1422e84bb1c1a000403c8f4f00220052004c0091f22002a004c0091b7e2e3c2988d391a4e06a2005c00300263e8c29c80711bf238dc69c836f018e0dec787800117320cfc7928023001e0d74706849b172e01e47a78011073a002c00ac55503c9003e2948e370a72000c0388df91a720dbc063835d0d8a3c3c5cb8e0d09362e3c0048dbf0002349c110839d08ba157c7d1837b00f23d3c0088b991e4a0cfc01184c502020b1c1dd85551f22002a004c001040200043088fa31c6e14e400180711bf234e41b780c706ba0dec7068b8f0a623c3c03c8f4f00222e646d48f25067e008c6938651011e07942aa8f910015000e0008611000200245cc853908b22e540018071172e085c6fc80111c6e2e6c05880e909d6003c42b8a9b002a00246df82f31b5100560468dd11ba608240ac8203172600a41d08027094215142ef8ba704222d340a7831501960a02009c0010c21003e0388b9b1f22000403c8f4f17320cfc7878f25045a37e471b853906f6008c1a38fa305861b14008800b0d860b2c22e84c506e219640068507058e3c3c5c78071172e000c05884eb042e03a40048b951da60cc4357850f1d7e0f7401f801c801b109417e819e801301c46fc80131a720dbc0638001158e00243268591171e14c4308800d16ae2d347c88fa30ea213844728d27001e0d340058fb50756284c07f40138012181416740098fd201c45cb8217000218445cd8b9900060034294831516ae2d3405882b7158e2e3c00983dd03f2215c1a4810908e6260c264820f03a2002437586770a19004e0008ac7002601c45cb8001000618445cd8401017e2e3c06287e9042e2e640068529062a164c2f3801500022b1c02184c8802b04e42fb809f06be0642009c4c9001301c46fc8d3906de031c5c78531172e085c000861117362e64001800d0a520c547c880b1056e3e8c0088d27069a003c00580091f6a0ff450889850b920e42007cd3900e238dc047400d8002122a003c3250c521afc4f9886f052d000e038800317363e4400080791e9e2e647698411000e00dc1988e371d7e104c3a88ac7046a06bc2018f0f1bf208b429c82c30d8a158401283471b7e3e8c792833f098a0dc432c826f084a02a40cf82fd0a0e0b1c357850f011a0bcc6d440078a7201c40018f91000201e47a78b991da6001c1988e371d7e104c3a88ac7046a06bc2018f0f1bf2) (ReplayFast.packedGroup 4 0x1d4414f80051c1a03d40008b991e1e3c9419f8e371d7e08d40d7822d00e237e429c82c30d8a10e401180791e9e107408d84c506e20ba47c88f0f00022e6419f86111f46005432c83d104de283c7da4005800a3c3c792800117320cfc71b8ebf000e08d40d7822d00e237e429c82c30d8a10e40118dbf0c222e6c03c8f4f083e3e441e88da9068e0054017841c801b00045cc8b57169a00147878f25067e38dc75f8007046a06bc11680711bf214e416186c50872008c1fc8857001236fc4118a9b0c223e8c00180791e9e010c4fa866109920b6c46480a3138a36a4179808d0236131400682c7031a066c05f808106fe04ac3bd83d6800b00045cc800b07f200244118a9b000600446e88dd302b215042328b93000a188c1d083590e12003c5ab8013008627d433084c90146040c16e40139046072c09c828f046e0f42007c857173207f431485430b5223240e585d912f1002e71b822d00e237e429c82c30d8a3e44787800700e237e471b8ebf046a06bc0008b99067e3c943088fa300f23d3c21c864500460d1c00a801300b6003c29c808d1b7e0bcc6d44009972600045cc8865171e055471b8ebf000e08d40d7822d172a01c46fc8dbf1a4e14e416186c508720cfc79286111f462e6c00180791e9e0044004800b082236a478780230a62)) (q (ReplayFast.packedGroup 2 0x16a446480a31586271c05f825f01ee0c6a002cb9300022e641fc8009000e01c46fc8b971b7e18445cd8e37001a072c09c800500122e64006800b10ae208c259807107f22e5c54d8003171e16a445a88c91562028c4e489c50272072c5ab8b4d10ae179412f80cb0182074418d81b90c2604b413d8156800b) (q (ReplayFast.packedGroup 1 0x260008076800f00042df4005800201fa001c5c100032e3c00080790006196c000800317322a6c41180090016215c1fc800509e2072c5c984df03fa) (ReplayFast.packedGroup 0 0x40028b990006001c004400380062e62000c0010931))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8200080a000088004001000000000000010085000000400100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8200080a000088004001000000000000010085000000400100080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8200080a000088004001000000000000010085000000400100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 58, 84, 86, 91, 100, 156, 170, 183, 187, 205, 207, 215, 229, 235] 0x8200080a000088004001000000000000010085000000400100080000000 hsat ?_ (by rfl)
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
    exact (j15.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
