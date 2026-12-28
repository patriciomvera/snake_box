import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1656c3584)) (leaf 0x1c22844f899)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xfa1b43284d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742d855) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17aeee2a4)) (leaf 0x1722a452889)) (.fork (leaf 0xb615c29843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a22c448889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf21642b849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x4e01c)) (.fork (leaf 0x17a2744a81d) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16f6d729e)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1a214426849) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da374688cd)) (.fork (leaf 0xde1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1887092ac)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1aa1742a845) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822e45b899)) (.fork (leaf 0xf61742d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1696cb594)) (leaf 0x1822844e821)) (.fork (leaf 0x1a214427849) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e635469853)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba1542681d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xee17c2b847) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e3346584b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x181efc2a8)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa1742a853) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19631c61883)) (.fork (leaf 0xe619431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642a849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021f43683d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x79072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x151872)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb615c2a853) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021c437831) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x19e27c4780f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b5)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646b899)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1686c929a)) (leaf 0x1822844f821)) (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b42682d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ba1742d84d) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae15c29847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1762b4558a3)) (.fork (leaf 0xe615c29843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023045f8b9)) (.fork (leaf 0xce19431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x1021f43d86d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x6604c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1508f0)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1a21c42884d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c16f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea2d44a835)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1141df)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da3346288d)) (.fork (leaf 0xde19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x11719b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1da2b45288d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ca354668c5)) (.fork (leaf 0xea19431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f22e45b899)) (.fork (leaf 0xf616c2984b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16c6d129c)) (leaf 0x15629c51883)) (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d857) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43b839) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13e2744d88b) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1857032aa)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xea1642a815) (leaf 0x20238440861))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d439835) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2744c895) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1722dc5a899)) (.fork (leaf 0x105159) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1021fc3d85f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f88f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1776e75cc)) (leaf 0x15229c52889)) (.fork (leaf 0xb615429843) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea35462895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842f851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14224447889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x5)) (.fork (leaf 0x1422744681d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1622b448831)) (.fork (leaf 0xee17c2c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc33857) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x10d1c7)) (.fork (leaf 0xda1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x10e1b9)) (.fork (leaf 0xc21742d855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d638c658ab)) (.fork (leaf 0x19226444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f89d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 56 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x165ec4586)) (leaf 0x1c22844f891)) (.fork (leaf 0xc21442784d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1762d459893)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10e1d9)) (.fork (leaf 0xfe1dc33857) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d234464889)) (.fork (leaf 0xea1b432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1538f6)) (leaf 0x1d22c454889)) (.fork (leaf 0xb615c29813) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63dc798e3)) (.fork (leaf 0x12e25449883) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21642b819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x102a03) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1706d929e)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a21842884d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1aa34c62855)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfe17c2d857) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x11218d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d44a835)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3446688d)) (.fork (leaf 0xee1bc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc2a835) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19431845) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2984b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3b47586b)) (.fork (leaf 0x12622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4781f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14e8ec)) (leaf 0x14e29451883)) (.fork (leaf 0x1a21842884f) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2744688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43b869) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1558fa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a25449815) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21e42c855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239464869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x176ee65ca)) (leaf 0x10d1a7)) (.fork (leaf 0xe615c2a853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235462855)) (.fork (leaf 0x1021c434831) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4748d1)) (.fork (leaf 0x11318f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642b855) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2844e88d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b9)) (leaf 0x1822c4568a9)) (.fork (leaf 0xee1642b853) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1b434865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19224444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x168eca592)) (leaf 0x1422744c821)) (.fork (leaf 0xc214427849) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23746689d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1762b45588b)) (.fork (leaf 0xe616c29843) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235c69857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2644a893) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21642a819) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43a83d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 52 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1736df2a0)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x2a03403005109c13024010) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xce18c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca1d432863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f22e45b839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de3ac718ab)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14f86e)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xc214426849) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235469895)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xee15c23817) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e43a839) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da344668c5)) (.fork (leaf 0xd219c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15687c)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1aa1642a815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d439835) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1722dc5a839)) (.fork (leaf 0xf617c2e85b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10e1e9)) (.fork (leaf 0x1021fc3783f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1528f4)) (leaf 0x1722a453889)) (.fork (leaf 0xb615429813) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c821) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de344678c7)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x7)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x63e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39857) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19231c62889)) (.fork (leaf 0xea1a432845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x114197) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f62f45d89b)) (.fork (leaf 0xc21742d81d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f63ac658ab)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e234466891)) (.fork (leaf 0xe21b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(finish h)⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4298)) (leaf 0x14227c4c821)) (.fork (leaf 0xa213c26849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x10e1d1)) (.fork (leaf 0xfa1b43282d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19623445883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xee1cc2b837) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b234464889)) (.fork (leaf 0xd219422825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x153876)) (leaf 0x1722c454889)) (.fork (leaf 0xe616c2b853) (leaf 0x1ae31c2b847))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c32863) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc69873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b21642b849) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239462865)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x4f01e)) (.fork (leaf 0x17a2744681d) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 51 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 43, 99, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16fed829e)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xc214426811) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba35469855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433827) (leaf 0x129822))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa15422815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1aa334648c5)) (.fork (leaf 0xea1b432863) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822e45b839)) (.fork (leaf 0xf61742d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x2022043f879) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e86c)) (leaf 0x1c22844e821)) (.fork (leaf 0xc214427811) (leaf 0xda19416825))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe15c23817) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ba3546685d)) (.fork (leaf 0x106a0b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d6334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15587a)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa15429815) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1021f42e83d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x176ee62a2)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xae15429843) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722dc53897)) (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744a81d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b7)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xb215c29847) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca19431825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 56 6 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca29a)) (leaf 0x1c22844f821)) (.fork (leaf 0x1a21442784d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ae35469853)) (.fork (leaf 0x1da1b42682d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c29817) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x112a23)) (.fork (leaf 0x1722644a889) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe615c29813) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023045e8b9)) (.fork (leaf 0xe61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21642a849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43a86d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x172ede2a0)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x1a214426811) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x116a2b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x19a3144684d)) (.fork (leaf 0xee19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13a26c4681d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x1da2b45282d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1aa33462845)) (.fork (leaf 0xea19431825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1722dc4c839)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63b47586b)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16ced229c)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x1a214427811) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b2354698c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x185703604)) (leaf 0x1622b45582d)) (.fork (leaf 0x1aa1d42c855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d439865) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe1742d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x1021fc3785f) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e26c4781f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 53 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x152874)) (leaf 0x1622a453889)) (.fork (leaf 0xe616c2a853) (leaf 0xda19426845))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14224446889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21642b849) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be344678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10114b) (leaf 0x85)) (.fork (leaf 0x1ba2f45089d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe1642b817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33837) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1131c7)) (.fork (leaf 0x1ca1b434865) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d638c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14d86a)) (leaf 0x14227c48821)) (.fork (leaf 0xe21442784d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xba16c2681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c45883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1181d9)) (.fork (leaf 0xfe1dc33837) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17def42a6)) (leaf 0x1d22e454889)) (.fork (leaf 0x1a616c2b853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a625c49883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x10a139) (leaf 0x1da39452865)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 58 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x150870)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xe214426811) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea35469855)) (.fork (leaf 0x10a16f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x11519b) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1da2c45682d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1722dc54839)) (.fork (leaf 0xf617c2d84b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16bed029c)) (leaf 0x15629451883)) (.fork (leaf 0xe214427811) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2b817) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43b859) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e2744d893) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x184f022aa)) (leaf 0x1622b4558a5)) (.fork (leaf 0xb215422815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19a324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa25449815) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4b88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 60 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1776e72a2)) (leaf 0x1161a7)) (.fork (leaf 0xae15429813) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c428831) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x12223c46889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee2e45b897)) (.fork (leaf 0xb215c2a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f460881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2bb)) (leaf 0x1622b454831)) (.fork (leaf 0xbe1642b847) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xda1a432845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb29a)) (leaf 0x14227448821)) (.fork (leaf 0xe214427849) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2444688b) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722844c889) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1816fb2a8)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe616c29813) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x18e31461883)) (.fork (leaf 0xd619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e638c698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21842c855) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x6d05a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x173ee02a0)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x102151) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10e1c5)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 55 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(bitC h 39 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f8ee)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xe214426849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba354698c5)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1722d452895)) (.fork (leaf 0x1ae15c23817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a23346284d)) (.fork (leaf 0xee1bc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762744d88b) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1568fc)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xba15422815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a31461845)) (.fork (leaf 0x1c61cc33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2984b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1111e9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a6ed2a4)) (leaf 0x1d22a453889)) (.fork (leaf 0x1a616c2a853) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10218428821) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1a228448889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21842c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x87)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae1642b847) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xea1a432825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x117197) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f62f45d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43282d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f899) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16d462085b68773263458343ab87fa2f2a1cdc89117a10e6612a86a2872f256c4d743959796086c1a8897313c5027e2c78597013e170410c4393978a057c30b81e4872329c410d438f970a231a1c6c2331112208c40d438b97820be404380e287130be411182ea86df08cc411884b10350db610b82ec86bf0bb461882e886b312dc259821883d307a45e2435791de0d421aac925125a2f721a9cb7116ea119a1a8c9ed13ce086a1a7c71d13da26ca1a5c5450ca90d263e68bc0868f29a4536821a868b1f445e04343986622aa1a0c50717810cfe4f08bca867b10f421c81dc8677022406f4299979e0e9c14c43338806102410c4331a0da41f2149c2931d910cb61498ec686570a4c762432985263b0a192c2931d81096e12d8dda8647096c6ec432184b6375a18ec25b1ba90c6e12d8dd284d309a46e6431984d2372a18ac2691b910bf61348dc685bf09a46e2426b84d636ba16ec26b1b590b661358daa85a709ac6d442cf84d6369a163c00b1b3d0a2e1458d4c858b0a2c6a542b385163522157c28b1a8d099e1338d2c84db09b468e42ad84da346a13ec27d1a1d098e13e8d0c84bb33fc12e826319e10aa612e8cec85472eec4b6429f977e20ca14ecbbb0e450a6e5b8875f11550a6627f84ec808b2f0402280de852f11140ee4295870a0fd2149cebd00023afa147c8d511ae236446d821b13f627f45ee41e583ca2f12146cabb157a0782140cd251a4e026a135cda304663692134cdc11b8605860b08bc484cb36c460a8db284bf37740c58dde84b7373c1218dd084b3363c6c68d63181a3592005c00b1b1235e2005c28d051e0a2c6a782871a820a04698826d1a4609ac12d825f04ca09a412c800b20f641e4659400b8016330212cc259199d09a61348cd884cb0994673425f84be33da12dc25b1a0d09ae1358d14851f35446b0428d85160a1c1338d751aee358c6b28d511aba353469f8d2d1a4a3004693425d84ba336c10e8cdc84bb097466f428b9a8608d46a2428784ce0a046974267850e0a2c133826304ba34046818cfb19de33c46758cdf02223372145c27d1a210a1e1368d1e85030a0413e826b1a250a061368d2084fb34240018d0a84db345c1188d1884d7096c1338d0484b7097c12d8cf484bf099412f8ce484cb09a41328cd684d309a4135907920ee32c2135c00b197d09a612c8ccc84cf096c1318cf284b7097c12d8ce284bf099412f8cd484cb0994133907720ea32ba133c00b1979099612c8cca84c7096c12e8ce084b7097c12d8cd284bf097c131907520e632b2131c00b1975097e12c8cc884bb096c668825d04be41c48378ca884bf002c65b425d84b2331212dc25b04ba41cc8388caa84bb002c65c425b998e09665de8cc280172ee465a4009801231a400542578012319c00542558012319400542518012318c0054245801231640054007801230dc0054005800a2fb40034243800a2fac0034235800a2fa40034003800a2f9c003400180022f94001423380022f8c001423180022f84001421d80022f7c001421b977e2eec5ec4219977a2ee45eb41e197762efc5ea41dd97722ef45e941d780162edc00441cb80162ed400441c79756002a0e2cb97001506ce5ca800a83632e4c00541ab971e002a0d4cb8d0015069e59a800a834b2ccc00541a1955a002a0cfc985000d06764bf8006832f25f4003418f92a2000a0bac94f000505ce4a5800a82e3211c003416f908a001a0b6c843000d05ae420800682d320fc0034167907a001a0b2c8190005058e40b800282a32054001414f8f26001a09dc78f000d04de3c48006826b1e1400341338f06001a098c741000d04be39f8006825b1cf4003412b8e76001a08ec739000d046e39b800682331c1c00141178e0a000a08ac7010005044e37f800282231bf4001410f800e1bec002410d800e1be4002410b800e1bdc0024109800e1bcc0024107800e1bc4002410580061bbc000410380061bb4000410180061bac00040ff80061ba400040fd80061b9c00040fb80061b9400040f980121b8c00540f78dbe002207ac6dd001103ce36c800881e31b5c00440ef8da20022076c6cf001103ae350800881bb1a6c00440db8c66002206cc6310011035e316800881ab18ac00440d38a7a0022068c39b0009033e1cc800481970e5c00240c9872a0012063c393000903161c7800481870e3400240c18716001205fc389000902f61ac800081770d4c00040b986a2000205bc34f000102d61a4800881670d0400440af867e0022056c33d001102a60ba8004814f05cc00240a182e2001204fc16f000902760b68004812f05ac002409182d2001203ec167000901ee09b800080f3032c002407581920012039c0c7000901c6062800480df030c002406d81820012035c0bf000901a605e800480cf02ec002406581720012031c07d0001018603d800080bf01e4000405b80ea001202cc0730009015e038800480a701bc002405180da0012026c06b0009012e0348004808f019c002402f80ca0012016c063000900ae0178000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1cde4ed8bca8dab095c36a40e381c62f0227ac4f5179d13ce2798bce89e313c45e747358f922f02399c7c717811cc63e58bc08e5f08d43ca429f82c20a7a394c00106b51c8e00187428e330914557471393ca2f2a387c9e317951c364ef8bca8e1708cc09c4541848a1502384c23100fd039e0738bc081bf037c5e040e181c22f02072c0e5178100c610e803083d707ac5e2439d800a0e72383c24302ed1c16128863883cf079c5e24077800601da381c23310350d36003834c87ef0fdc5e5470184ae2eb21ffc3ff17950fd61fa8bca8dff2d5c5e846fd96b62f4237dc00917651be65a98bd08def2d745e846f596b22f42379cb5517a1192e3258bd08de31fb45e146ef84621d2a376c7f117851bae3f38bc28dd31fbc5e146e78fd22f0a370c7eb17850b6600486e08567235c1ea427d85b20acc6cb8d9904b235e46bf8d691aa209f2159c2b30dce1ba41598d5104fa35ac6a982af0c660a0415682630d060aa46748bf319d51ba61598d651ad2354413e46e79ac635a46a8827c8a433e242908f8a8dcb12a41ac84b5096208041028bda8dc71a2c0af82868dbf2f140a981f303dd1b76218835908e1153e2a781dc8db72c2c64c8b028d071a0c67e44238846410236cc423207d0ace1598d8485030a0469446338c6634da151c221054518b613a8c1704f1102e79b840b1e710a8e118843d0c59065e73288dd1ccd05d61b88175032e0a8a36bcf8914de3e2a369ce6511c6399a368cea30d223a82367ce731cca399c61a46cd9e6e27bc79c44eb89d62f3a365cbd115de2bcc5aa46c9870a16e21a0c15f0b6d01161a080448d8f1cc45e146c5963617c2360c3590d6310c427f846e8d470d44313821a83db07b45e246a18eaa1d3c5e0850301bd1a7e21884f08d3b0dac338858e8d370d9c2e085928d332f040738bf101c51a5e3ba838e8d2b265438b89ae8d27212c42881e08d2325145e1468f85fe0b9a11bc239046e0772343c7750fcd116e22d8bd08b0b062417343fb87f62f2a163c85310aa0782143c61f0b0909ae10e870a84d316fc1e64267931a2c644db407b80f602f40ee4265896a12c45ed425b9e6e106c79c400b84ca1a1c12d826904da36fc135800b1aa2099c6ac82c704b235b2005c2c704b20a1c6b88d8700163682343c25f1bd109966fd8df90d0e09946f5468784da36ec18c832305bb097c6f3426d85ba1a1c1598d8704da0a1c6b946879b3a0acc6c18d78856709b46b78d5104fb09746aa426d84ba099c6ad425d85661a1c347826d04fa1a0c12e468f850234aa343c6331a711a0e3418bc319f21cc467d468397962f1467d805d19f119f675780071d61198e77780051de1196677e86591dfa2f3c1d98efe8cb32f2c4c88efe8c9f2f0c7db84731f7119068098b2320290b1682e825720bd0a2e832800920cd0a1e1338d5f051618cc1438d3c84cf0b14320828104cd19063198d3a8c7f3b8c1c38ee08c6f150c04f463582aa07cc0f642c39cca0b0c73346339a66122c69a46319b1a363c407880d043518be7988f451e8e3cdc79c8f2b189a3c82316c08b00fd18ae5e88b6f11022d6a313c963136d18665478a8917b9184e46c88d706a1181e00083a50c0d18365cc8b1f1609182e5968b151611181e1b0835a8be32c2c64d8b048bcf1d6445545cf8f321c4c38545cd941e1d443a545cb97861da43f4813b119917267fc85cb1ff516ee2d688f107a116b647988f506a116ae05582188b532f445a98c9f16b50a5e22082968b3b128c06184a88b0b0e142d7458195662ad40f0413397861fac099857d8fee086a2bcc7cf178115a60bf8563828607cc0df43118f8a0c440714553932e26640f045518a8e164429fc5c10b86086229ec9f913fe086a099cbc30fd604cc3f3407d80fa02a42da453b854e086229cc09501bd14de33983711592164229ac145079914ce2e181450b2514c62e181450b2914be1be85c10a5b16e460d85b2885f10d4217452b945e3d82294c81110262f72293d0430d1a4112290ca7514e6086a28fc99315762c1228ec67108cd146e4de81751365144e4158aca8a1330640f544fb91d22f721fcc3f9179513de70c8e2e855739941558e6689df1da446644ed98e21fc222ec54508b90f765bf83dc89cb1fe443a894c89c32f140f78c1b03d1137e1e889b089b3209440d44d7a04e0944814449d985a0b9a24dcf8909723e2a247cb7f17060f42246cbcf09de3144275448b8eee2f0a244cf5b1ee1121e7e182451f8911d68238474890b2f3c22184ea88f7285c1e9441f883e414223ac41f209d11ce55285311795117632f865288b7194c615864888af0ba461482e488a7272c4e289b088a3148c5e5444b8cce2f6a224c7970e9510be32f864c885b13b45e7442b8cca193a214c46b187a11b2213cb09194e2c1a212cff90b8a3fea211d03b0ce640f2210c9af192e26b220fd04b04aa41321efc3df17850ff65e281ef183607a21f6c6bd179d0f9e590898d109e2c1a1f2c899112e07821ebca1507ad0f8e5e187ad0f761fb21f0cb9f17650f7e3f38c7d0fd106c61ea88c703620f765c18bdc87b7225444981e087b3314c27643c5878a2f3a1ebca1303c107be0f78bc487ab234464588c887a713ac5e743d193d227ac5ee43cf89de2f3a1e6c593187a16521e4cbcb13ba325c4ed43c595320efe21884f28777) (ReplayFast.packedGroup 6 0x2112456c1bb18260702454c369096611ba452c35111ca1fba44fc71504d5226e4ac89710e79225e18f82ee90fb213442481e090f31c5c13548758a92151c0ee4871806a14e22afcabf0abe2f42436c13d02b61c2a434c15f0d161b8c387870d070e188c2d74867826a04ec378486592ba1cf2430c9190ecb213c48842018ce6197c37a41fd83fa08041ac474b8eca1d2a42ccb6f0de5211e0fb803f0e8514265e2850903d1211633986f28a9f15342a7453997820c2429c48438aba2064047842890830524302836b0d3a316c2c6483f806a05f4018483d87061ca222ec45d17a120ee0a281be9073052404a8309106f10a42ae81be90670d8c394455d83e607dc1ac415982b21c2a2adc55d0ab60772415c605029220960db8c1f0371206e0e0881983e607dc10c48178cea205604a84669027213c59085f090230c7c17f817b05dd1b1642786c4901f2f445b68ab10de520363d086ee90130ed41db81dc8fe32adc55c81e08fdf0f4446f83508fdb2adc4ba873c8fd73e5424d47e98b7e19e42dc47e79782039c5ff80e08fcb2f0409187e3811e038a3f0cfdd1fdd0ca67e98faf06511f7e7c68f9e8fbb3d947bf47db9eca3de23cacf3d1ea50ab61568f268f133c44793467d9e223cb218ac67d0629196633e86588f0f39ac73f47859cd63a123c1c31b1ca91e0671f8e548eff38fc72d42df85be38ba12fc25f1c111dee6f78e088ef3097c70147779bde380a3b5c7670f123e3a3b3c63f0f0e3dea31fc63f0f0a3d9a31fc3250f063d52192c2fd0f023cfa17ec2ad0efe3ca2156c63f055a0bf41928ed28c7f18fc78942ad8ece0ab43bd8e968ecf1d343bc8e808e9b19043bb8e6c8c830c6c3b58e5686370c6c3b38e4086370b7c3a68e3085bf0b3c18d8e1a859f097c16f8e0484bf0b3c12f8df089cb24a400384e480ff08c4044822d00fd112650a874f0462222c3b8844889af2e2c56f4339974e2b7219bcba712dd0cc619c833684bb09743ca428184ba35fc14086411b290b3e12e82cf06623602211c4d708451e2e3c584228f1f135c3c747d98f161e3a3ebcff720091f567fa90048fa73fdc80147d19fea400a3e7cfd91fd11f367ec8fe68f973e9c19647c99f0e3e6a3e3cf851f351f167c38f988f873e147cc47c19eb63dca3dfcf331e911ef679a8f488f773ccc7a547b79e6a3d2a3dac3211e391df63be8f1c85273a2c14947b39d1a0a4a3d7ce631ced1eb67308e768f53398c73c47a79c6e392a3d2ce391c990aa61548e268f2f0aa4712400b9c4a002c70747959afe0b3a12ec79504ba355a3cacd531ad50a2e82a828a8f27414c1454323a0aa416218cd05320b109b61368e0c85bb09b470542a984da002c708427d855237ca136c79305ba0c8c18c827d04da36f23c9c2a91bed1e461548df48517415c145441fa092107a211d03908451e3e81b84228db340d436c478da0661b6226bd01109ad1e2e80784d68d074034341464fa0161a0a319d0090c650cb67da832c86573ecc19544879f62121c3278fbc890f121c7e447899eee1e1e7b187859ea21e0e79d87819e4a1dfe31f8f0e86433b74190477d9dbe0c8218ecedb06391b4676c831c862b3b5c18a46639daa0c5232cced105f918fe19286590cc63b3c31f8ee48cc7198c77946598cb23c02149ce9f05250b4e74e82d2855f3a64157467d9d2a0ab2192c77b064a19f474986d11d4919f633e8eb28ef739f43bcce690eef394c3b5ce3d0ecf38b43a6ce170637380416fc25f1bd90b3e6c9828084bf190412f831b05be36d46c882ce84bf097c6f046419afa0cc66a98d6684c733ac13142c599d2098a145c33105160b14831428b851641aa198c3310c820b148304641851641a226bc4d7204a190480d44d789ae40ba341c6832046190480c468389ae40b2319c6332042190480b463389ae40aa196c32d0c9e3f02196c4871f990cae195864f1f7d0cae2438fca86530ca43278fba8653121c7e3432186420ca431f8eec8653198c77d43218cb23c2218ec31d064218fc77543218cc63be218ec6591e0d0c5618a831d0c7e3ba218ec6631ded0c5632c8f0485fb0bf418a863f1dcd0c563318ef485fb1964781429385260bf43688eac85fb19f475d42d3865a0b4c3688eaa85a719f475c42af86560abc3688ea8855f19f475b42ad86520ab43688ea6855b19f475a42a985520c8413e8db906290aa612f8de485030a0418e82fd05a636da140c25f1bc5098e157863305020ab413182a90d0511ce2398bc28c4f235446c88db11ae086c30c86268b9f1a4c2a981e10e5a173a3a5c2310e9a1d2a3abc2310eae1d2a3b1c231010e01fa3b0cbcf09fe1a7a364cb210771194e33f86c88c4317c45858621179504e61198549027e04e22e6c2310f2e1732217cbd1086a197c2178c310ca518e610e85ce89b308cc26c4535846202c403f43618b8614d21adc00106c2151c1ad451b848a29dc55743e1846606340ad8138831f063c28d400980120f822e3c23108910cd63488334881f183c12885c7081e18e23aac4a9188212aa3a4c07100ca129a3a3c06700ea129a3a2c2e718460baa0bbc2430b8605540f9814502ed1d0e0dd8c1103791d063ae823511ea29f43ca464d97a2194c618864c819b08d406646518ca22f42324c64917a11cfe003894c8e7b00044aa473b84a22cda39cc0051311))) (q (ReplayFast.packedGroup 6 0x14bc5208243178a25dc34689e502d614bc0918bcf122e2f2c366894105f23a3c2788bc313023dd46ff8d790a4a14647278f21085a3eac6a88fcf1c563e747a78e7b12d6088c502903113961b2c16e9007055200ac5e2868d179e13c4292851912da05ec5e282f905d20c5c499866d0c061b52015c99d043a00ac1d4802705d23c2c162831704ba28bc41487911c76381c3d38e231c6a391c72e87a905261ed43df857f1c3a38cc7218e591cea3a1c16986d11e323cbc7a28f590f8221944b588e702e23994289898290cb27844b5894113023dd47e78f4f1cce260c3468ab10a2605a463088d10a5a1dbc1c388649483284410c8671012a10a4233847706c614b44ce8577004e1b5407481251265289e111897c930739bc7ed8e8310ef149c1578f570cc63d0441fcf151e5515fe70988771c29149e293857e8a272ac44b485128aff3dbc7c0883e82db180c36a416b979e2794216816b07520e944ce416b8afe2f1417c8bcf12ee279448b8bcb02f60ba418b868d09e22f0c6bc85250a323c842168f9d02d62f1434684f1179e149428c896d144e24ca0b5c99d004e0edc51c9007058a090c5e2868d13023dd4366817b1e1614bc09182f905d20c5c4a085271d1e37fc7278fab1aa23f3c7158f4f1cf625ac1118a0520620b7412e82a90f22381c7118e350f4a20a471d8e471cba1ea414987b50f7e28bc59089e111ce05ac0b681711cca38547398e1d1d0e38cc1698e430da2396478c8e6f1e5e3a0c7a282af1eb2198c3e08f151e563d047ab8f6f1f021f243f587cb130515fe5e7897713ca10b427885190a4a2f1417c868d02f60ba418b8a41004e0edc2138b21115a2c8c0e681d3037216dc2bf86d5126529064ce868d178a13c45e785250a3210b41da896d084e24cc591866d0da928fe0bd8a08947319c404a8a338852119c23b852d126615dc36a49e1978a278433686030da9278634689e113be1a4c3b785cd07aa037c0b0824b047a23e41c84a2f915a05240e681d3037216dc301893290531a3412088d7049e092412680df105222b40dc81f9039a180c1c84829905228b6495829a944f19b430186d4943f038c06f8747009a086250ecb0115f61bca50dcff915ae3fea50cc55d0381285e071804d01bd284604784b70851282e70981fb1c2913267c484c91f15282610c8819007622b2502cdb3029636c2501c5b3187e16da500c08d0a7d27fe59189ba93fb148c4d383d293f71a3433f897c93f338ec72149e5979e140a4bfc97f160d278e0a48270921327b448449e192660e1c346852c903b1a4c40e49df957609424eecc410b69146e09d88e107a2146c5ee49db9cca23ac73349d196422c8c0a4858f0172267401580270371272e5708ae30de502ee31185b701760c5c499486590ca13640f0483f8f921fac3e5883e93073e8c1958fd70f9e260c49c49bb829216520b3c8cd02ce231a004cb2f001126e61a883d10ffe1da437349ab96422c124b9c03513390e464998bdb0b6611dc1cc425192b61cf206bc977170a2f3c4dc897717962f3c1288977170a2f3c28c8525093212545e1869702c2088c2d785b312fa035c5e285bf135616fc33a80d705f205ec22b831717b6180c36a425189e209445508bc284a326ec5e28bc316c62da428b8b8517961a5c4c0877502c20d1c4668a6512e6310c10d813b11c226b412889d3165e2cb45ee8bcb048a27a44f18aaf12e60e424ddcb85044625f24dcc8f50a0611f4111897d0ce6025423549358c462f1238cc9ad1269094628b84fd001205ec1e884570e320c9c5ee8251135526b633c85bf0b6520fe3e68fa3127220fc7f149ab8a162f6c0bd831708ad269e1d883ad03b9267e115822d03b9267610f822103b9266e395870c93130bfc0bd82e892733fac21287d11fe23ffc49c49879d960dc476649859f56145c7d6496b9d9625ac76649338b7e24ca05dc6230b5e02ec0ee802b005207924c1cfe31fb62ac44b48aca903b20743814981970a1dd434b8167119925fe59f8b0892fb1bd465386fe928f1f243f587cb1f461f34195894691b7235446d497797a225dc33f864892f7086c351896312f331bc4da497784462f42133c96904cd25c601d8218813302643af80de8247363c6c68123025208624b7c70303c125b61c1852c92cf0814382495f84360d1c4acc97314c9236e46d8bdc92ab3e047ca408181021c224a9cf951f4505366d9814d1b6120fe1958fd68257015441f411b8256046c373495181ae2f6a4a7cbcb06a2086c4b98712929b140c216494b92ca26ca4a4c6931609251e3e88fd712723f8c7f88ffe928b064c5e24941a03a188c80f49398fb2193c20f878d063211d43c949358b6a24ce2de8bda925b236410d4929864e2f6a490c3b1075a08da48bcbcf09e2312421649159c863962484c71d1209241e59089b0920b2c84481c9b1191e26ca480c8d9119923f61a8821b12ca099a47cc5bd0c2216da47bc8d90eda233247acbcf0a0613c2388c71104d523ce58c8969025b26bc09689b691df2f4411188e58cca192a471c71f165226ba3b8c7710ddd237e5e08a910e3e2f043af892b0e690bd617a831706bd1d665e087f50eb20d22469cb2d16222c32460c67f0d1a1be237dcb2f0df522f655d828d058e09aa459c5af0946058424583d4845f08bc40848af965a2c4c58648458cbe) (q (ReplayFast.packedGroup 6 0x2f6a005c2f9001504d609a813b0dcd05b65c08008829b11e423b852c81af10947ff40b9892614b2005c00b0e8a2f12015c09513c5002e10b8bc5179e279421686cb00562f3c4f284f11786149428c8917179611cc21689771e9e02e45978b2d0c46035c4a0891717961b347858e4f09e235e45e18e8f1e4210b47d5816b1aa23f3c715810b048626044e58f75062a2c842bf800b029a090c7158fcf1aa205ac7d5842d122e3c8474784f11af23c2c5e586cd1282272c7ba83150afe002c33988a91642042c5e181a90d1a205c04a837110be10a44d9842108ee27a40e38a1f07ba1fbc272414d902e02541b8885f085226cc210847908ee071c2d788a50639035e520814d1642035c59089e5122e2f2c597802b09e211cc4bb8b6916c6215c4f040d7942219cc45482190006035c40b809506e2217c21489b308f211dc4e283511486287a0a6c623148205344c4831702f62cbc5b68b6916c6215c33a821f044205244e8890302da010c33c88ad037207e4317414d82f628443398390817300ac5e789e509e22f0c48b8bcb08e610b44bb8f4f029a2f3c4bb89e5122e2f2c015901f0d9a3c2c72784f11af22f0c29285191d1e3c84239842d1f5605ac6a88fcf1c563e7473d89811eea02e4590857f1306059c3b78223043e08845029031101209643cb900712fe1e446ff885d10a21a4c7038e35051a000470e87a5133a38cc0138e491cba1ea414989cb1ce63a1c169877d0f7e21dc40b809506e2217c06f80e90e7a26cc2108c0d137e1ec437040b982f60ba418b8173004e19d40a4899d0172205c5b6858f0b22180c4994173915a074c0e681490372180c38c8491145d05360a68b21130600241408977179e27942788473122e2f2c0048b2100562f0c2168b6916c6087c110880912fe218c42d817312050a0640b809506e2217c21089b3038e0d442898769147105365e7891702f60ba418b84f10a4a10b47d5814d179605ec5e18b6f0ce620a419c85c3028a14c445685371646010c4c184ee829b38ec41c8bcb0d9a3c847858e7b1d1e38ac505814d1bd609f41368e211c6a05ac5e78d791aa209643bd8e1d1c6639243cb87a51c9e39743d482931c86396473a8e8705a61df43df821f044220248038223206205ec17483170a4a14647ce896b16da1b447ed8f191e5e3d147ac87c105023a0c15786631e2a3cac7a08f57203e11cc7e789b9144e149a41cc839012a17fc3018a3294871da41ef4a4182aa170c1dd462f8c062f6a18ec161119d002e6ff800b1f3a2f3c73d896b16da2dc47ed8e3b0446087c1108a050f4e40c4404825910ba1eb480387911c6a0a4c7038e470f6a387472e87bf1c6639cc7218e871cb20b4c73786d11d063c641578f2f0cc63d1478a8f591e561f042938f411ead0c564a08dff179e13c46bc85250a323a3c48b8f21179610b47d5816b1aa23f3c7ce8e7b1bd605340bd8a0b04fa096442e88290f2e381c3bb8e351c761e9c70e84f71c8e088c10f82210f5a38cc72287811cba40c40b688090526396473887871ce611e48038e831d0e0abc169831d062a1df478c8f150f7e3cac3178f411eb23d5c3e085271fb62db404a8428947323a44664a3384ca10a2289c35107a21da447088cc82e70d4428983d10ed205cc4664a2789323dd2140ce4f1ce21e0414084f689df13bc4d948778d9a3c2c7a7896b16da2dc43688fdb1c763c647218f2f1cb23d147378f591d061f0443b49cb9cca239c733498396722cec58683b5076e2672414c67316e228441c8c8a914110ce63398b711152210a015cbc5179e279421686cb00550a066ff877684af074c45642418c0202ea103c9330cce0e6205dc66b0da900ae5e789e509e2149428c842d00562c645908b23131205ec18b89d1029219a433681bf03f22f6a015cbcf13ca13c46bc8bc30a4a146448b8bcb08e610b40b589771aa23e74111821f044228144be880904b22e0c5bf868d0056081c0b6824117860d4442b89c50ed2095c37380bb0276272a120c9e10ce2025442f846706e226ca103c473044625f4346900716fe2e0c110821f1cf605ec21382e9062e081c5e584730482093c124824d0502217c519890306a227ac4f486130ed21d741ea816111f20e4412b882913062f72103ce3b137228e47478e2b140a217471a8e470f2209b415487a51c9e39743d482931bfe381c5e586cd1e163c847d5896b0f6a1efc431896b109625f43468941170a3dd45bf8b8320621b347858e4f1f9e38ac7a7890306a2279c4f582350ed2276c1038e731c3a3a1c71982d31c861b4472c8f191cde3cbc7418f45055e3d6433187c11e2a3cac7a08f570a4e3f6c5588969101e10845cc86191052238456583d518c20a7c19c8ad893c3240c42f8094939705841ea416d931205ec18b8a2f004e07744b689330cda05b219cc339106926e60a482809307249445542818a5e28bc1408027037e0774301893312d921967b48f7d1f2113be1a8861309dd0a065e581cd03a620642d78235070e0d44389425d8ede231a12cc25d04b20a02103ce131c2a07340e982070a7e16da42fc0430e3e037a42ecdff05ba2f145058e2090af2f0c4e289b89053215c42e885f0a26240a365c3a9074a2672289c35107a21ffc470873e82d70b140218262805725dc513868d05f2090c5e28bcf13ca13c42928519085a) (ReplayFast.packedGroup 6 0x249a0cecb2103392dd64b48b19135d2dce23984f096bb2dc437a4b5b970a1bd25acc8870de52d5e5b68bd096ab3e8c1954b5383222d4602a80308c13182436a4b4f851a1be25a2cb4517a12d2e38f89ae968b281c5b8888110ed2d0e413870292fb25f45e848e392d2238a20cc7cb0f99105602180e685bf105420c8bda859f0b3c16f84f7141637f202ec05d17891a665e0808d0d312a167c88487950a3e842434acf959e3fea104ce130412385259fc93d12212cf6010801f02462f045278bc292a73e044a9832a88333cdc20c8f38882b3ce479b841516772f2c36647df9e6e313479c441993de10645e546518fbe0ca2325cbd10c96315432846bb8d762f3a59bc98d16462c3259ac1c117ea06fa4c8c183030e0772072c0e517810ece1d98bcb13212cce4998121024e14fa598c0cb043101be138806f04ed2cae72781971cb239ba592c6170b6a310457246358c6a2f1258bc03b162b07dc0e1453b854a14ea062c5af018a16da438cbc10a0621c45e04b119cca399c36988ed17b918de33883690c6d1b3e73a86cf1c9e3962580c9cb13b6086a2e8c5d117b5084e17f81ba842308441098bda95ff2a0c7f14af1987211aa575c6170b5d2b9630b85b695c30da45704ae391222e145af4ae188de2ffc2344adf86d2086256ec93d118d2b6648d875f0e692b5e4a6800304312b364438b7116bd2b1e0ad85ae958b0c241384ac3964226ba55fc051005a07aa01ec03d04312ae634888ce815b02b41324ab780ae01340de4ab3979e140c21f8916842b037c03680e0841f384c70a820f042a08622bec7f50af92abe0dc8097037509d65e186e118ee1ba204ec271013a09d2363c0d10431017602e86c7179525ee7f587d10fb2107c49c8ff11ffe193c3c68475174a25ea556c07300da09ba555c149155300e4553c18703712a9612c8d78909b1e8c426872d10f12a5e35c880e88cb2a5c2324a5d812a29743388a97989e119a54acbc502aa07cc0f549838486086a4a0cbcf077e312c34f473d951a2a5c5ee428186e227fc39e426384c6260c4a08f471eb23d04140427d858a37fc5e28deb141609f47038e1c9273098c49c478b84c61e2a3e5c9830f950ca64a08983065118ce1318632890f260c2434791858a1e4232cc9870cb1198e4c386628e9b0b140b5874d1d091b464c386d08f6b261c3da42dd858a0b72545c2c504f9097e0b582c504bd09b6162826c8c7f05ac4c382c50c7e3de217ec2c5130e05ac17e42ad82d60b144c382ac8f070b140b587828c830b140b586408ecf05ac4c382c50ecd0c960b582c5130e0c947a9477982d60b143bc4a8782d60b143a68e7e85bf0b140b582de859f0b140b582ce84b30b140b5825886370b140b5831b1cb51e9e15487a68f4b0aa43d247d984c61f62211c26308451e3e131878e8d07098c341464f84c6193a3e7c9410f9d1f364a087cc8657260c195432d93063ea41964a8592823f52541c9411fad1c0654b870094ff2f0427e80e294fb1e743cf828c94f3086429f83690b2129de0dc8051037d06360c6819103b9066e5e08507142d06660cc819b03b929d65888b1717b929ce29183d281cb03945f780e294e3283450781e094df0104184882a94d710c41ac842894d32f04283803701bd131673282c11ccd12f625e84c517b5299e3618ba30e89298e1d283a903b9297604a867108c9296e5e88891170a1be252ac8c111211a7e5e785030d3d294e17c874494a3140c2144a4f9b1e1ff46c648659ec2126c4324a49979e1af414c44079ff225347fd4405880a101c5ed4a47978203845fe80e49473052451c4a4597820104288853894872f1418f815f03d900ae338802a9473010430281c29467102c7958a2f9e163c521dfcbcf0a060efa513c41f0f1a11d44bd4a0591923214463425d927a223c12e49ff9316263c0f049e5964225224f1c6c30d7216a21afc45706be1b0c2d449e185f21ae43a249d1979e0e9c4dcc50707b30f641e749858a4610c4251479796322c32154c2c50f2e0aa45058dfc85530b7415449419f9e157c7e842c59b62052c6d9426392822f120b5c26302d62f0439082c493073eb47d5898512ff2a645e0497ba0b60a2a4bcc1890c2a17ba4bbcbc105fe00d406f496b829206e2480c187120111765e8867f08b9253656b8ad50435188e3118617160d20ee0f9883a92972f04438899c928f284445482188e931d243a380e69263188c30b8b0c924f0e1429184ac920300d40184113929a2f3a088c11302221baa08ec6f1023a1baa43bcbd1170a25f242ecb850d1a12b242dc7691201215e3fc87fb17b920e604d875f085104ce5e1821b0e5604ca414cbc30fea1da437840338066012401848178c2e17ba400c1e303be16da3ffcb1913fd1fbe4da89b70e422c8c0dc40ed8b22163c07689328b8f1dbc2e34009970600223becb2313611c66493892f07a118be1b1862e833b26c40ce89ae8cf71c840c380308cef2f1402a8bc50c3e057c0c881e48ce724c40bd82e88c5f0e04394457f807200c229bcbc30eea0f7a293c53f0775020605280808a2719dc32b865489df20043ff8bdc89272f3c1d784918a4613aa23cc72b17850e461a8894b04350ce62d785b706fa029e0538218862b0d444bd42819eae3dbc7c08946838f0d4410d8965136d06a64bc89b682e7104410c413b8cf6)))) (q (q (ReplayFast.packedGroup 6 0x98a640c6cf12711e565ea87948e9b3544628874c8f832f543e0448997aa122212fcd5104bd18fe5ea8d5118a20c3431f42ad9aa2314415647839aa231443c146419aa23144320476797aa31446a8830d0ecd1de66a88778950f35446288a8684b3354412c44f798a213da18dcc511aa20c6a3d3cc510f4d0aa662882a91c6e393220fc6cf083d11d636784748bcb2f547ab45e398a238d22f0cc511c65177e5ea8f588107029404187088bb3177c2ec85e30bca178440b8bc48cc319d433086f2860b0c140fa81be98f72a44390873489db13b437845bb97962a84396873686af16ec1ab83d0925b235c4964951827e1c2a192c1490cc2163a06ec59312a2163c06e859285fb31445ea8d5105fa1e543d28324944f1b3c3c78a2698f3157c40b4811933e204263bc053009a15023c2cc511aa238ec32087850e9a31d61558e4e929b174c11a894c98e739c471d878098df2c6c4278b0495d71a2c57542b985722f6a388c7270e2131ae3c282ae98d32c8c5824c6797a22dbc5ac4c658c0a06e20a0c1410ba9318e58c8ab11609034602e83f681530344054821898c324f462ec87b10c100be017805709c131662c3858908cd315e0a485d48fbf19fc4488bd08f4b3c843ef8f228d9f410c34690448693314471a87a483ff397c36741fd83fa07fc1324345869231b41a24c5589161bb215ec2c1057a0862325c2230c95314e0c08bc482b304fc0ac4c519c5208947154c4f979e141c2164c178b2e305c2c94c4d80ae0862625caff1fe131163c480b18f0e196203fc0b1086e01fa621c7db0ca1302e2558c0b095931060428468987f2f3c2798c4b09e12a9e2888aa6987b2f3c35c8112987335445524be99c8a39645f44c3793be3cba4ddc5f71375264e4c9899503c130d60ee80b1094530ce19982b708092b1e29183d28ab7156c1c28ac6985f214c3814aa786d6297253dc035154d260e2618a7b130530b64fd83da9857010c02089b4984f08641b4809e98472b7c1ac82190a7e0e72610c4730e1930761578e6f1d05306621981dc982b028410c44a58946313c252436d85ee0db2603cc070df1304601c81dc981f21942434c0d842e0bb20aec15d02710abe18682ae8cb30c3432c42d3861a0b4a3d9c30d0f650a4e186829285fb0c3417e42ad861a0ab2192c30d0649302633881490b1a316c2c74c07990e1bda601c1dd027e300a602c68b0156129a4c1c9830431300e43a853f07990dd61ba872898032e645cf885697ff0c7c1724091870a194c04885ae97fb2f0401d87e697f312b403584a297ef19fc34686fc8cf7015433d489785ee225a5fac14905ee2674045827097e71e6c48d891096872ad45a14bf1828e170c2ca4bed8dae3dd24fcce730d9e065c4fc4ab985d2127455c471d86a21a8c38e890297d7198433f8443044619522eac67104e1174e2e985d504312b065918ac10abe163a4f9cf3713e63ce25f4c2ab1cdd2b5e2ea8ad68cbb197436a4be79e6e3ce412d817297cb001410d4ad78ba62b5a5f1c7cf0eed2bae0af8aea97c305841b7488b9112222c0f0453d9e6e14f479c4bdf8c3e2f2a5eccb890df12f5e33a865f0df90e4e5e2831f03260e4a186ce91061a3a3a136c26d1bfe381a5eacf4f17123d325e9c79f113d25be3f8896e979b1ad421d8112979319d45b6846a978f200c403821a977f27bc2088bca8c7719d431d86fc977b025418482711777309c1374bb980860c240e04bb7805a0702236c69108ae24f208ec7750239030e28584fd17b502fe05f80c308d9032606880c908d90cee5e0833b03b90dde1bb8728976b1e843d181e0976707e40fa8bda97631d443774baf961a32045814bad8d7a064c1774bab850e187c1c28c5b0b612ea67ca8b5515fd2e065e784310a462e025d3cdeb0ef6387470f8a0b1bfa1dda5d2c2ff093b12741744b81979e0e845c04ba185ee2e764ce82e6912f085c44b4b97927a1e6c3784b958d220c7c4664765974624f43cd876497272e8c163893d17231e6c4884b8f890e2e367c88f930dae3dd43ed4b8b85f20b9a5c4c447179d18e607f8638970f0be41734b8189fe13d23adc721135d15e65e0875b0fea15e25becffd0d0514de5e18aa10a6d081613b8c0304f107fe0ff820506b118e634986388ad30bdc2b44a9f8cea23a254bce65057a399a541c46d180611ba4a4cb6d11d1192e5e886610c951ebe04e82188f532c6c4a447318f5e1ea47328e671cba30d472741378e6204dc39a48e997a21bcc64586f690db1e843d1828c87c305041f047cf9af2354412c451b91d2146a3e6c17b0546202410f886c80a3164c0df81b900a214fa3e5c7cb0f9d0cb619687ce8cc70cb43e642af855e198a16ec2dd1c4109b61368e228f9f2a0c3e746d195063f92190c6d1130e0c8478f4a398da23c6a4efc6d11e310cae7d2832a8503041455d828085d70be44ce82ea8c5f1af417c8193112d10e61d684390c5d2056338881493bb1b0c54b4885861228e2400cbcf0a460e8427941e383be078c4ee88008ce7246c33948839326277a117c6b9045d1fb650987ec906722143a9880c8d03151c1c1883286831a041a045d19ff23fec2e485d08a6b08b4222853482db2a7c0b642418a1e0902303c54708820e0c30348499106208c42487028ef71e443bd4b7b8862148c1c284aa8fc71f8c5e04b778862) (q (ReplayFast.packedGroup 6 0x37ac013885501ba24d45d181b902922f1430f8bcb131a0c9407a8abb058e282c6ff827d0bc2330424e8c531e42306c5e780f1098e1b346f58a8b04da0d242f18e490e621ecc5e0830902920cc478587b50f7e35945058891061a1ddc27b8e4504623fac2128fdb1746401c5e18d7910da1dbc4198f9d0eae38ec3bf859b2062189474482d313be3cbc7a285df0f8216ac2f28f411e563c541578785167a15d40284625866a0aac73745758c062f04184814905c204f413886690aea25b40ee8977006a13f45d988ac8b37190c31e8270898f21546598bc2893b2e8c52a8abb18590c962a28c9683732e8c49a8ab10f2e26345ef40f5864a2a7a06ecbd10a8a03740dc8bce81db20645d9851917f103765e886b9179d009e013817b178902be5e8854504c5009e01380dd05ee0b9c111859b02923fac06a8bcf0442333478584251fb6115c81880f5093a39ec7ce80af178a1e3407644bf9f123e2c25f84c717b503b6218867109e213e4076459b979e037417b82e708ae1a4410f8225004e166c30f8bc48b372f2c4c6859b179631145e2459b9782002c14b8035115a074c5e2445b97963c8436686288663010463242638c962f420dccbd10cfe116a013c0dd05ee39ec2cd8ff91fd62f3c500903103723f6c0a4854701aa127422b8ba119a63c2c7ce80af05ee03742a38ba108ae123401388ad03a62f12057cdff01ea393c7ba8deb151609b42f18349126a401c29187cf17963c845d387770d9a178472487311cba0a4c4fc87b51d0e1efc16989df1e5e3d142ef87c104c63cac78a82af1d060cd427b8e13141602bc19886248eb710c413284ac83730bdc41e814905ce088466d822105ee2c644b481491522159c43a8aa90eb606e266dcbc119af159c53d8874988b074c6224a0184460b9a41ec98d1796187c5e240dd81ba05ec5e242118b82168414b814901e22f04500883d03ba021c0408a1f0a7e13f401d8211036d28065e080f109c6139c5008cd506db049459940dd979e1ae436189490292335c64b80dd1e163fac2128fdb20623e7480387cf06d9336659984fd14010db673d8deb151609b41a485e3174e1784724873105261ed45e28dff0c3e282c3bb8bcb1e4213dc3668e450f7e07fc74382d313be3cbc7a285df0f8216ac2f28f411e563c541578e83066a0c7c1b64cb395760f6c2e3828c953f2a7c6594c97926a157c64b8cc699af26345e5861f1789333666680dc985b167c61686750b2133562d0859f0b861b1a669c60515510c963cb8325161933360c38183052e33344c84cd19d0e0b4a667caab10e922e645c88c512f9332e36583d888a3114424245d39ff2174c7fd4bdf97be2f1202dcbf900b62cc22d1ce1d0bc1037630281490b26168c2d0858f0cda14cc5558607133a169417b82ed14ee2cd466580f50d8e02bc28c80dc999b298c41e4c35852e30d2665c607052e33264ce813c998f157c2cd88e90cea16322d2c5a50b3e305a4a4cbd1156225223c3c7870cb133167a085e49987010410949b9874226e2660ca8b04da178c72481ff1c8a0c3465fc77709ed08a604a86dc844f089c11481dc892312445e74cbd808601044d743b387662f3a65dcf891f162df426384bf04212a965488aa499072c246418b0c997313dc7224cb78db632d65608b0699671e5c5868b230b1d0c6e5e18d79149e0c6a658c4f70f010de6218835906f1260e7c48f8b0992260a622ca9102f60bdc58c8969029232b40e087210841042e3b4810a8db318cc23ac6d908e91e56622879495033c5c79549839502260a657cf7d01b33d042f28f6881ab035406c81be88233cdc2088f3886bf0bb4112835e995b0bdc0bd8b3498e71c2c0028b008f0f393c6b18bc1178635e46518a4f150e1e1c0cb8e3a8c533cac13143359c8a31ca198c335066218a2555c2f7155531ce7278b2b1cb231ca2d5cf751ede32721bcc4ad09520de42d54cab96da2d7a654ce83055d1b1e2568bf90d8d328e6b18bc1178635e45278782993b3e043e487eb08322d543e88aff1fe23ffc64dc64f144d32660fb80530e850dfe1bf8728992f2c8c586432596460c92552c35115491c6e38d89b09403291c5e0803b140203921ecc3d9179d25367fc894d1ff532567b58f7d09363e420ddc30703751d2e5da81e10e5a09aa2d6c7a10e950d5e2d68356855b0ab417e879508163c2a649c50b0da932463c48794991f1a440054b5997a22dc45ac4c8d851a16a23b3cbc315421dd4378416b82d61d9c7ba86d70ca12d8e5b1897c99132ec40f0476591221d925d8c21d0b9d1dce44787731761321e23981328ea31f4457f8750990b1c84628ca9112d226ba5eac4730ea92df6264821909873e242618f8a961f2c644c68b0e90532a441a88266826720a409947519fe23f7c7ff8fed16fa289a2e3c7510b8d25864b087ec82170434085857d0dda31c4414470b9cca0af4733413d827a1c2a22dc44308b523965e8843b11c92a96481871b0d45055e0ab8706853310c414c4a73852e0f4a4c3cb8914e5052e0a581be8e272f2c19f8c710e2524e6396889e90ff21fc2e3478d85e60c5c174476b8ca2126a367c78d08e9195e32b865b17b50ca633a8b6d0b1d0c366a88aa4859f1b3c3688938858b31446a882ce82d72f546a88c51061a0ca44c3816b058a1dac7cf497b8d9e25ea131cbd50d9e) (ReplayFast.packedGroup 6 0xbdc0bd814901aa185c30e8ba9179e0c3435586c3178a28741f0832905ee05ec0a480d517a2185c0138b850c3a089443b86710b52157c10885970b8616842e0859f18ee052417b8a3f00320234556826f056e01a40548bdb09fa146407484af006a0a5a63bcbc115ce187c5e58bd1178632cc64e8a3a97530bb418b81d3198e22b459b855f04222f6c28c867104ca13e4037859718ee14fa23ac6910a6e2f02186cbc508ea2f1450e83290c3e2f2c4c68f0b06191a5e1ed81650d2d0c366f58a8b04da0aa471d8e470e6239ec20f8bc50c3e3c845e586cd0f7e393c72e8a0b1af209643bd85a313f233444ef8f2f1e8a177c5e18617004e1b5c80390311f3a333c5e08d63061a293c19a8dff0cb232a478b898f199a2fac7b58ba8999f08841128bcf02f62f0c1f0898908da095c01a85d990ea0a5c005432982920bdc5e88bc502f6181465681d30bb20bb40138225044221dc6678328943b2f445a2888116e2287401347698cb21e0c0cb80b08e5f1da4397445b97963c2c3668f151e8a177c22d4cdd8bee331e17b8cc6996b32d45814cdb8d7a2f3a66cc969135d33561d6837e999b2f2c79086cd1921331e0a481be9983018c2514cbf89fa24ca64eca910e2a1082400c5071001324e4c68aa497533f6c3e28f8308322ea24b5c30912d52e2e4ce8b8a8b3317dc0a486710b3132063f888e8864719b4649428b86460a2a5d4cba91901326e11b8bac992f1dbc3754c7b9f220caa62fc31f1551061651c8f2e827b061409e45299b1e14a46c64b2b9e462f2c78b898f1e563c2c2058cc48f2721ec49688aa86330c643c94ad9965632a2088cbc30eea2a84088874a91cb2f04548871515b110ae4728c5f0855319612c8776988b3cbc619cf450bc51926221864888eb0bdc3a2442b887610aa211cfe11fda40043278423063211d43c949978082141c06f4961932e2582446cab5111a20844188c2e985b21ec5f946498cfe1922319cfe11fda4004327842306460a2c23ac4750c6610947fe4c0d9e16263a5c7c7dd171d1dfe5f58c9c8c4b38ec721877f0c492fd64ba868097df3e0c7ca4ad7870e14b24c7c67d198a17943668f230f11196671d8641016231d432c479d98660ad420247738f3a1dca15cce651cce0b0c15c49399ff22b5c7fd47d78da23fc42128fff0fae326a2adc2f70d720b9a009c013001e156a228c451179d0b265e78c310591042e0858bc28f8300540068bf48ecb247c3b247b3931e1e6449c43e18a92087c1f043218f660c82149c29306411ed63d987b4883f0a4c3da4323883e0c8a18cc41f0631177e2ef87c097d7177c7b745e38bbe3db216ec2dd0bc509b613685e285a73a2416945e19c3e17821a4c5bf069108a62818228950f2a1c5e74a5594aa2f4214cc299179d2fa663d8bc097bf2f0401d812901cd03762a280dc979b2f345e74b978d8610b256ecb97178518e607d86388503040c14046378042007431b46a58a8605fc2fb88168c5f085c31746298d4a18a243fc74f10fd0d161a28bc0910711cc014848c8873151c21c484d931e2132340ca0d110510ce2198680815301e4054433597d20cd224ec2c713262c1a091cd8f1b1a12740914a878876140c48b47298eea2b721b9c3730e51225e0bd88968cb32a1c32c40cd812603325d3c87b12211d367378c6a855f1d3415748f191e2086a56ccad917812aa617b8c0c953f13dc3bf4a5597322da437b4a018c3e2f2c4c682c70e96269431149b9837e2fbc0de427d84fa17822f2cf430bc91d0640187690e8125de5e8828d0ae924be2af85450ae924860bd8bc105fe00d445681d5103224042718214829f053c525483d97a232cc4744833978a37fc50582fc80b7016c2564785979e10c427f84f28eaf26e45e7474797322c7449787008cb70bfc0bd864b8a5e28222bfca630afd0f7e23983de8c7b2ac43cb46318a322f6a2cbc5971826164219fc38704860d4419f46298c06196c28583130da905660bc81588b571dbc419459b92c6279c4da458f90a60b1c4c982508aeb2f445d18b588a671b0c35c86f316e22f42228c98d07661142164c5231242121212bc17b0592095a26ec92d119d131e42b8344893b00145e342ad8c620ab21a6c99105cd0c366b18bc11bd62f0c6bc8a4f058906ee0fa81ba83b71b447f840f19bd62f146ff8a0b197d037635c8bea80a33cac6624027804e03745d181b9029203c4108824b00a22f3c5e286110c3e18745e5898d0c462c8c2c985a50b42076c06e8027126a01445d18bc50db60c320edcbc106120d240bc817d03b6307c14b81b70076335429f85190e8e2f6c15b834c864b267417740f5931a0ecc2488bca80a32f0c01380dd037201445d1814901e2314c5e2861f179624d44c680f510aa0a345e78325178224f4436876f178a1874308824b0292084434f84730a321bac5ed8bb300ba0c5c2704325804e2f1406e8855126a2e8c0dc814901e2187c5e5898d01ea32cc5e1424b8292180c336858e842319a42df859081e324d42af8545198e2cdc5ef4051804e03740dc8149174624d40788bcf178a187c5e5898d064a03d40288623196e2c8c33686690b26169429985a10b820c345e08309069205e40be8c1f052e08440db824b0076287c26e8cd486932f041848149037e0c1466c8bb2861b187c5e58a7d1786263449c8cb280a3))) (q (q (ReplayFast.packedGroup 6 0x64c35e8c2f0e062bd4636cbcb1462232c3098713178531ae45086fc97a72f3c80386bd0d492076418881c91fb0d444c6871b11f92ede049826e936731b44d94ab9903208645db81e88b9714344d745bb932a0b1c5e94335a00e17a42ee8af315de1bf43158675184d0bae17c83348223087407e8bcf200e1af450a8ca114262f0c3ba85cb07660ebc1da8bcb0b761cb45508af5178a1c3c3d9811113da2f0455c839505d5172e5e790070d7a11ec5e18b89179e401c6358af50a4631d21cacbc317962a84348831f0b96059c1ca4c75979e401c35e811317822f2c3d94c6b978631ac2918bce98d72f2c4cc85ba989b1a4418f838e988b0d8c2c842a180f201ac1504c1f870e16c2023c1ed008e07920dbc309029225ac60f81b68f931f240f3cc1f03cd30fe0498c17896e11aa4d5cbd111ca329452d435b87020d6a332c84f1355143e33a86650df911be287866b06d611ba50eca1d0431027e10c8367013d1eee10c853f0f752ffe7c9848697cb20640f640e581120392575c1f303ee20641be8aea975b07ac0b0850913ef24f450244a98a2a02ea147c9f713ea0a3a038cbc10a220852032c07100ca12a2033c07500ce12a25d4c18d16a12bc6578846893f3390c72f89f888e30dac23841578a7e086429d8156974f2c8c59081be9723154c3a5455b81fa156a5aec523070a2fe23e7c6690f9d2bae363852c8e8707dc01687428aaf0e0c2ab8aea8cb33ffc327865896b71c7c594887296572f140f680c510312bf649e898095bb2f0c42b8adc89eb07dc01d88ac88ab2f3c5bb85230862115427a4ae9810e106a572c36910312b8e2a1853f1375238647088a4944f3c2c666497f82c207b232cc78f144e1b3c32c83188e0b105c382450d8a1a25fa567c8910df12abe4568aaf18992b165e78503086210b2560c22114a52ae61128a5294ff07dc02785089463267c5ff48ef90ea14b205dc60301751f5e35586b317b5190621d8bd88c4b2f4435b88ee89ef3fac3eb42af98721e4470385a30eee13dc3128e3b0c820abc63a8c6a92f317dc4bc4a2b952e048a4fbc8db13ee0a3a50ec53f06f616e2399cbc115221c7c3994a03828e170c2c843f997a22db41fc43238a7e305a073c08701cd0c3e2f986a7061e0c8a20dc14915890fe63f886f282e7106c0b940c187f203041fa44df931a137a3e4c6910f9127ce49e8ba6932f24f444888fe9253110466a441197820c244cb440989121f0a201c403081210423cec3171251104615d879c84b73314595841104b61c2c05849f1945628c40d448e39522238a374c6e918fe1b9a4f3ca910e3e10824b0cbd116da320247fc91f172123965e8889116b520b60c986bd0bdd20865e8888716b91f3e15d826e8f9305840f242bb857e0aec10c45d78bae1c12048c67f01211eee0aa8ae48f272b3c7fc477f824e01da343c93d0d0d004e33f80128ee705542e18a02880327bc200476b95622b8a35dcb890921196635d8ba317a118fe7908bcb0f7e1eec79b8f3913e63cbc4f889df160218f673782d28b4b239c5f282bc8b43277c6224027804e03745e7459f856a1c1a2adc831104225ba257c8ff11f62c0a24ec109105a1e4a23acb19131a320a22dca0f1725092e5e0879f11c904465e1893d022103b63ba88cc815313f428c8c3e804f24d40548bc517a2116c5d18027141e2834163861f179603b4591898d0c4503b65e2893501522f4422d80271712281c5078a0d179e03b45e0861f17960b1c5d186db051a1ecc5e140ed8292187c5e5861d058e2e8c49a8309131a1b6c0dc8cb50abe2af42d286690cda164c29785a101da06dc021874b1785009e49a80a917a22e8c4488bc5004e252430f861d168a21dc52d8bcb0cea157c55d8abd0292165c560824b179e170c2e0898d196e12740c0877317820c245048aad011a09bc15b8a7f1265116e30b8bc4869319c41144335933a2eb2054c33501521ae45e740a9866a2f1430b861f17961874054817b17a226342138b23163205245e786c30d561b6c2af8abd0b262f0c1a487b314e232ca19acbc5066a0bdc1118744866b2f1430b861f179602a45e8898d084e2c8c58c8c088653006c00c801d14110c367a285de81532f140bd8bcf0152088c2ad42cf9ac62f045e18d791946293c18640f1931a18f2054cbc50c2e401c30f8f211796282c6f58a8b17a202a46ff8e070b46393c1368e491cba27e415487311cf633441908a071eea40c47ce8bcf084a11d45e28617200e187c7908bcb05ee282c6f58a8b17a202a46ff8e070b46393c1368e491cba27e415487311cf633441908a071eea40c47ce8bcf02f62d345a38b9f17322bf457486c30f9e03c419a8ca914723cbc3db82cf02920bdc3038cd317410b3e78586cd1e2a3d1479585df198a2fac7c087c90fd62d54196845b12d20b3c2438c95199a288c4d788f3136e04544f589e913ce29c4588816501621e041948e3a88b7187c2128617200e3f6c7f5845a88eb11d4785898d0d9a277c3de8f2f1e8a177c31e8fdb1fd61dfc6628f2b1e2a32a419a80f104b235e223ac14905ee05ec3038cad19a6074c4ce82ec865324b455c430d8162065c32c42118c7e1daa054cbd1179e2f140bd82f70c3e185c5e58027015225845b6894910ee1b0c11283db05da1a3c08c847481532f3c18686ab0d8628745e2861f1796) (ReplayFast.packedGroup 6 0x13644c948df83322c6c5068a0f0d262ac42f88161178a2f2c3458baa909321240b08bcf03322e8c55886c51796148c63783b3110e2e241e989e30d1a2eac5e2484983322e8c5588c6f141e21244c9442d933a2e1a0cccbcf1712336c0cc83a7085a06645e784fe83332f0c399888112d22ca466d8bcf1712124c5e58199076a0f6428684210e2e2cfc5e2419999b629845368199178a2cfc10e82f917391cce5e088df12561d7c63e8732967f25a45948a0f105e2dbc53887f11596150c2e28b2597c22c92587c21d133929b666d8a6115822f12530cbc319b62e242498bcb1562283c506887d110e20bc5b78b2912d22134565896f0a8617140b08b2517891db63b68a6d14c9004601b801083df2f140f68bfb03dd278611189e08dab224459f4655846e1952181c3030da923de55888f6808f011c0aa8218929f140c535490b92162f42487c51317890fe65e88a0d07f1242e3f888f796de0e7a3d0c8f7129d16062c08b0e8f3f2f0417f850300760cea2a7c3b7076a153c40446b786c211e2330cb2d165e236a289c51317821e6c5e14513921e2e4c35285130a86185c52087a105fe17dc0c4890b179e1adc1da83b70862140c3cf8a610d1a14bc3304ba9851a2f423d0c08f096e2f3c2188a508f3f17dc5e783b5076e140c5308a11178621b45eb88a9128e1e7c58b46618f3e2c5c3dd451397261a94485890f0a262f3c5e1879b0f462f042238649193e21b45388bf7046620242a1852f05fe17dc0c4814904422c5c04087ba8a272f3c2fb818917261a942a186171216243448783af076a0edc3248bcb17861e6c3d0886d1782230417f86610aea110c11b86290a26195405482ef062e0c9c32b8933176623e42dc8161070e052c1288bb48cc30bfc2fb818901ba05244ce866112922c5c0378ae28a9f056c2a74b938d7a2f3a4a8c3a7105919263248bd08d6f2f445e7843b0c9230f2192c2f7064919262aa86b7076a0edc11b86488a9f07742a78950972307cc0a281c282971c0c1c6814a93372f2c4f6899a8a4f150c2934b8d97820be407149ff93221a3a128c9ff04a12dce5e186910eea1baa322c2250c892dae17c899d05d92cce243849b1f21191632286f8819b02ac0664af397a22ac43154adb970a281c5588caa918f151423cc2190a7e11e22a5c16102be231a131cbd10a961adc1314acf97460a343324a7f95760a3439680fa910717dc1b046af80ba220c39b42d98d5e0b621a2c74f068926ce4d989b694c31e6c5e142d98a4a0b62015c3090055297e0a281f31371293601981dc94632f445388b58902f05fc40b49a597e230ec5014615926a18545d743f188e60fc41e442dd85ba384c1368a8b1bd6309470a48e18b8a2b6a14ecbc100860a7222dc89108b520764488b928fdf06a43f745bb858e2e42080c101103900460088ba884b7096c5e5449d821e127207dc0fb0b75072e0e588e091d729fc5e246878d0e2f0a054c0a9179d10ae2158bd08c9319245e8475b927a30b21cfcbd10dfa3284379435b873e0d6a254c31309511ba63748bc282570ec409545a591d616923a3cb6b0e8d18c6318875a9343024c5784979803a0064107489f8046007c1074879978a05ec521436586ca12cc5414831903226e23f1c68b0a5d1ebe1ac8c0a8f3f2f0409f814512e20cea053c595014e06fa39cc3ff00960fd234ec1490d391c8e5588c668d3b181434e46a7959e2f4213bc14704ed0cae5c6832a8ce70ccc1d5404783da011c60a43ab97960eac5fd83fe84730cd411c45dd858e07844c98bb510f116664f687228ad3140427c8bb28a1f140427c893288f30da42cb4137934a0d444d08136854b0a940bb4467829219c45dd8c5688a70a9c5db43cd8a86086429f83690b310e565e786bd0225029e53b80a6871f0dac40a436d809e07a219acb3306da047c29f40b381ee02cc599423997fa1f8c29f40c594be031211ac79f113e1c54229416382b607720a8c54312660f32088c6a70da903262a186bd075e25e2062cbc502220f5c1198a1514260f6c5e790070d7a281c6508b8903262f4c1d983af076a0edc2ee85e9101203145e7900717a60ebc5e5811107ae0ecc0c9861714260f6c35e8ca11712058c0b0883102a208e4064861306a22e5411a81e5008e017419a8235200e19cc2f3867516de2b8a19acbc10a062dcc39b9007076e0ed40c986170c6a0bfc64d833481932f3c8038bd3075e2f2c1d980c9200e185c0c98bd307662f3c1d7816302c204441eb8239179608cc40485e9142a0a3450983db140e32845c4805d03ca07ac5ca8479178624b4389800515e62c94526838f06e22f5c40c855d18810e3e2e2873881931c3c5508bc2818b2674151848b019203140b08c4d05ee0bba062c2a30916401c0c9861707b60314001801d008e0e5402e881903d5031615190070d7a064c30b828d07b60314045899d200e1af42818ac105f22e8c28780bf0f5d03165e0838f200e185c25080c4871f08642b48bc30eca2e82064c0a5054502fe06480bf0b690b96281808908cd08e63ba8bc282c72f3c8038bd3075e04441eb823310120edc1da83b3142a0a3450983db1942298480381930d7a31346178163071e401c0c986bd18da2bcc11c893d178508e61728a31047231ac4654c6d98da24f45e1438f871e20445188bc317822e8c5f94c2fa00e)) (q (ReplayFast.packedGroup 6 0x14ca5c9cba310da1b524ccc6c3179d1c8e5d187228d37221434d8818924b1cc4492429399a20a4a492c925052518e64cc8638972309643c8438f867a0e3a362cba315621b1231cc72d0c712de60af8baa96c7393c0cb880296bf18145c84b4d87ae296a105ccbb0416083425f4b3f839a0eea58ac1cd11592bde06e8bce8273056c09c480b9b1e202c6c647c9978a1a440b087c895c329c4566480190022f3a116c4b315c1028e04280a3087a08b4384453b8042006417c853b011a085c3164913979e148c4a040e581ca2f023efc87b12261f7a153ca0b1789033615384b70199241e4c9890695a3089443b49239372248c0de4ac38d1a19fc37f4789812a17522f2ccc50bca1e943c4438f8a220e3a557c61f05292a6e2f88b0507660a52547cbd1142a26aa208cbc1010e10422e3c8950b8d26d60448a508a3b022c28e466f88d611a4286837113690c2e26884cb17650446337830b0a0204421d3c3a70d6a17ba544c47309e5267e1da843282bb267c0ae81dc94db1af45c34a61970a0f6c37c42f586b208641be84ac85d30bd418b86f30d860ba2525cbd1140e2082510c4ff179d079e0f381e4833f2bfc0cf42959796148c14a49cb9576272a4ffc371135d272e1468abd1761268e4ce876293430e3c52e8371158503b65c280ec92e305fc2fb8c7892df2dfc5b14937956217c2492c9f919a1054e5e2817b02a5248e6428bc0869b0bdc1a643f3979e143448b43c980ba0fcc1e448ff86b2268410c48f78e9e0b1a479c73904311ef636385b88f6f1edc3de87a51e5d206e184870b0076206a3bbcc390eed1fce3ba8aa10fe519660af8658914b246c3af8b79093913ee4f589e9039613ec452471b91ae184c38d45839396276c47945778aee160c4dc48f386a21c6e38d81c690373994262823b103523c670385a291bf2f0c5da8c9703c1222e044870890e70084011801d0cbe231a424c50b197d04961328359060e04945fe40e181c20854557480797a22e8c353419d8e3e0672009c61f002510be5e8867f0a8a10ba401ce5d1ce519365e8867f086a19323fdcbcb1e421b34028445d97a210d422e47df926e24423d7c4310f5d1dc602e83b3070a148c30f89cf07e91c064918b9b0e010abe6ff8bc51bd60aba3b5c8910df90a463ef8bf684bb1a340b0829104b9054e0a981f303dd1d7628c85408ea7013c0fb81f08cb319645e2474195ee2bec3ad473f97462f42378cba30ed51a1e49e877502cd19ce5e2815b0cb3187c0f246479746318a267cf89099e3e2a31dc55f0bb631a20a1c023003e050c40c8cac8c4f19d4037460d97861fec54d86f08ac7017449a81e48ac323dc5e842af94160aba138c56d0ae609c227bc14914ed0de6291837888ab2f2c1d0867288a31a3431d444f909e23fa01fc605107615741ac803f11590e5e5488396805b2f140fb88ad005a13820a7c65f029d113642a87b287132af414683d70ee10dd633a865f073d0dce21888a886ab07cc456434f86ba0dca1a5c523190e2f2a188c71516e9084e1ae8374838b00fc58a41b396aa121c19684f68357197c4a341a7811e305a0d2c219103200ec10941a18612158c4b88212833f3fc43e986588333200c403839082e314bc10c416f97862a84343414f8cfe0d2a098c2f7104904be440812f16de2ac40b483b3131a2f2c5e789dd02621bfc3468455168904c65e7816913ba1142097c8e3029e2a4c0cc814f15122a3c5498b6f02d2238c5e081a112d220bc5588acb1346069c0b7834f026204bc5e5828f179e2ac40b48b6f02e220bc492873f10e61a444278c5313ba115a0b8cbdd03562d7c37f8ba30d86245c227844d0c8e27fa0b7c969105e2b2c0d389a3033e2f3c5448a8f15262f040b8816f179e20bc3ae88ab123224945ee89dd03561bfc21d83890a8a323a0b7c21b15a205bc30c8925115621cc04d87530612213c62980df0d2600d400089dd174106664818bc105f2025442f4171834e067c0e2817111e218620a7cb6f02d2238c0d08969105e2ac456588f319b206a40cf819902e2086c3ae814e833325a45b7882f15622b2c0b4819901362f040d28503179d069617c885e83432ac45cf8b5f170506660d38a4b115606cc0d0835482d3283c5068bcf03322ac42b087a90d86222c46f8199141a283c3498ab1163615845848b6f105e21244b48acb034a1ea45cf860d069e05a41ab862682d306645068a0f0d262ac458d856116122f145b7882f109225a456581a5179e222c3d48b9f169a0be453381690eba22ac126892512de2a4c18886190e822f0a4b7ccd9117505a65e7888b141a06645078ab10ac21ea43498b1b16122f145a68b6f05f2299c4248969069e20bc56581a5173e05a44b4834f105e2a4c51088ab049a249442f861915a20e420b4c3150d2a05a246fcbcb156522ee281885e82d305a44b74849971206644248561141a283c55887a9179e1b0c4458c4f07520e945e2899d14a522ce0ad83ba911706645068a0f156215843d48bcf1782238c44586cb178a0bdc533488b979e28340cc8a0f156215843d48b891782238c5cb84fe8ac328342b0888b132915865e78b890ac21b0c07a45618766283450781990d262c6c5588b0b0be224d45e58a6111be05845c48a07179e148c55886bb13c61a3445a88bb070a22cc2b085b094c3283450786931562) (ReplayFast.packedGroup 6 0x1c17f8287171232144738a0f127a0174028855f16920a3410e87270e5a2f2c557861f095e00142e0892d063a0eea257cbcb14120eb41f0899d0102269a028c00717462f0c4f9891d0fbe2f3c4438b7117820bfc1438b89111e32146318fdb11ce35943c887811bd61784530873116c63c2c3da8af72062065c7278f9d141601745198bf712de12bc589893507ba37fc40587771972396463c89df00a2148c5ae892713b20e1450480cb07ed01462f087771972396421290071eea2f2c79086cd186e0c340cf80511e2a1d343c18d78959b2d7432d488f94de2f02143c17b17862f3c497888716e227ec2d582870a5e001c5d18bc105fe1dcc5048b5d17961cb406e8976850f0174221844512ee1cb45e5888f050d26fe5d38930800f221c5b8885510a629c44fd892f03022f3c5e08bc3174616ac17f82c7051a25dc1948acd088618a45bf8b83190a1a044ad83870a5a170c2df85bd0a7e1b1c5ae85250a322f2c5d98bdb115e26fc45680070c3230aa634cbc10a0e010430280e098bb24d459b48e794be2c8c31d8623148114f673388e71cc9043e01180211675042608381090a790436086810f0a792d0e00c801b16751dce3b98a5f14822f2c49a83b8959729bc5e045c5812a29422c0c17b0b022f3c5e0843118d1160663e8bc317962f3c49e8af717a22f0402e817917462bcc5c4868d0c2e2a5462e8ab117461cb45b7888712d228345078a71058e209c5a181611632160456585430b8931762818c970a26317264bcbc105fe192a63ecbcb179e2bdc5e88bc100ba1b140bc8ba315e62e243468c7d0a0606e454a8a1105fe196c51f856d06e531f65e58a0d141e0b1c323464b8a862844325490b97a2221c547890a981b2f444438c7c8cfb3c2c606867d173530b661684868f433d8424d8c428b8b17143d04c8f9982269a49bcba3126d1e8649a83ba8d0f1a1c3d0416380c6058a08ec11d1785273e18f8c8f16050e9e30b8555074d04664e789d91619045e08c811712210e9e0bf83a688b32f042818b77070a12cc22c8a1e992b03745e74c8f80ba24d40f34c8791a225944964aaf955e2f2a642c98d0ee22f2a1c9c15f063e0e4c0dc81e499073cac63b486197462182640c523075e123263fc05d02c207aa3a7c0b504c91cd6291823103ba00344d3812b16a22f043a78721078a1cd25f5ce0717d531f65d185608bcf24b42f34051938a27640284c79832e18f2158c2b10731191e4c686468bcf179c10d4c77998a2e6a546ca8d13d226c263ac84f16422e8c5834c6f851a2d3250ec7731439014679c805098db1e0c3a64ab79e2a2ada635ccb9153d2de63458b7898d3140c48b4c1b978624f2028cf2100a112464d38490956f2bc460d49b5936a0772454cab711512d6e4178b5a98cf06ec189826493172f140bd855d09c11fb64c587ec8bb7157c2ed8b230be10ee659183b894672bdc2d445e3986628cc2f142ab855630720cfcfeb14723e0424d87c51f2a10645aa819e989f38ec6054c4d8dae3dd47be4bf197e2309a21fc43f179d31062fb8a5e987b185c2934c3b8a8a14ba61cc85316090d1648d834480ef07dc0278076985f2d8c71d89f895a33c54568422797a2089c2154c1982fe2c5a326c67516de19325a5c42914a214345a58bc090b3202435243cf8a1a0f3a32ac79d08ad175e32f8654886f10dc60c411d927a04721bbc85917a1083610685d6867b077419e83768fdb25743f647c98bee29da2fdc8cd0f92232a1d3c5fb074d30b67ba8c9497cf2f441eb89aa96772f9c59d4a5b97a2284c52d4c25861a1e942ef44cd976615a4266846a8f0b1e145e74c1b9866178c3d2c7a51e550fee1fd8c4907ed273651b8f60905b00440ee44f785ee13da30dc3af0c3620b2073cbc105f2039a3bfcbc10a0614e23bdc9cd138e26da332c3b30cc917863bd85e11bfe1dda298c8190efe086204fc531013d079e0f38bc4982f2f0c06f80e90f361ff427648bb812a22ea60ac0b1041e32c2605ca9f183a2ae4603c2ab12492056281881497fb2e446bc4bfb978635e4527877897d7282c2d14be1876613ca3c2c52307421e12263c4c717812f4e5058cb0977b05ec62f4b0b926a186c5854bbb8ce22ef25dbc431128d2ec640c84bb09822eca5cec777196124967278cb0915310c453588a900da08622c8c5951876164212cc2590bc237fc63248d9854e32e23d3c7a712490a4e3c08a610e622d8c1494125824a2f0238dc8d90e35097e5c8825e8bc73d1c2f14b9b9e8e2faa2efcf470bbd28e67a28bea8f6f28e43db4af194723cc24efc9df0f6d2b464ef8f3085a739c41694ab99ce232a216ec2dd1c8d2a6e16e8e4885530b74154426d84da391a530c26d1c911e0613682a8858b0b143c04889858a39123bdcc390ef51e4661c879084b309643bd414b9112052a4c8cab9178919be578866e92df188454d41a582f606922a7c17f0a9d011e0238bc488b7283422d488f98362f2c14a815b134d1c8e5308bd082bb26440ae46af80aa1aba128c10504a1156e449855a886b088c56843f992de2f421d1c6171789053e21a814e8207040c1fc401187460042080c105020105e63918bd0827305e409c44ed89da2f0a406cc0717a10f2649a83c88b8f283c2e346458ede223c40643f18abe191207dc0ff01f5075e49a83f08397075c0e5453394e2))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac3428c23083a2eca063c3290a0610c40d5854514be3174520405b97862f2c5d1805b1232213c5c9881280b72f0c5e58bcf032e393c6b287910f021eb45e08f21200e37ac50585e114c22d8c0bd82ff00b61b347ce8d79018e008459e8c6911123c2c72c87b50c7e18f461b830d1bfe0652063cbcb00062f0c4c68bc102f60bfc19480ad16e224f44438ba30a7e063c2af8abd157621b414682c70e22239c51f865b000a1a344fd892d1712233c466816109160eec49a802714021c340638bd4831f2f040bd82ff17962f0c02d83290a7e35e47ce86cd131a10947ed8d650f2237ac2f08a6116c6282c0568b71032e393c3c087ad1e42221c5d190071eea2fdc6ff87771972396431e83210f7e063c5e082ff008220aa0c7cf0b186e0c340d18043031e1b6c4738935147e196c1438c3b125e05848188a0d033e16ec66287031e56207c78a812318d9068e17f817b17962e8c45681f30cb624bc50682c70bb625aa0cac5e11112396478584251fb63c847ba87830e9a3c547958cc5033e0374818418f9746214c42a82c7146229c4128854515ad045e221844711d102b650785aa80b72f0417f8bcf16e2000c4438ba3156210c45fb805b0c8e03c458c885310aa29c42d5858f058e0e1c4de818f04ce010c28b87e70e9202645e7843115620bfc0bd8b71127a214c42a890d11f629c424e898d0b560b1c44d8bc7115a1bb43708819091611cc2ce408580820bfc0bd8b5f066215cc32d405b8d8a2b2a003c2ff00822d7a001c887174601745e1800718362fcc0ca80850596001c48d888718362e8c5e1879b010a2f3c5f98195022e017405681c7155e0eb400181e50519000e5e18007110e2e8c60d8bf30346126c7ba8dff0552113c13e8a9b0e622d8c78587b51bd602b43bb8a0b1c9e32e472c8c7913be021402e8bcf038e06b47b084890f863c8c61b83850a46187c1fb8197032a2a54803828908620e1430f87710a462dbc58c8bf716ee2d74252805b06b205cc2458c7f0006321c4d942899fb61094144867f20623e7420c897b15fe2d547ca8f810bc61d3465142cb863e1962144c431070a148c5bb805b06b2262c02982cb1159071e5e180071236221c5d18c1b022e2fcc3cd8085179e065402e8439038e079414641c7910e001c60d8bc318e200245e7891b17462fcc2188747010a187c3b885230f36065402e88af05121a345fb8b65098e228c0e388cc85130e1430f852316ee12942ae848b175a2dfc56e41e58e6a04e416b8672838f233c2458c7f0aba1d52056c007178612bc05641ad9236221c5d18c1b022e2fcc4298b7114e2325441e41a38f0a02167908bcb1786001c5e78dff05522e8c4438c1b089e09f454d873114162fcc0ca8deb00ba401c7ba87271ac61ddc65c81ff063a3d8424d81e51e161b343da8f9d0f7e12243e1808507263f6c2128419063631e461b8c331f023e545aa8aff12f640c435c8896810b2f0c0038bcb0e4e0c7424d8f751ec237fc1548ba3110e306c227827d15361cc45058deb0eee32e40ff81e51e161ed479086cd0f7e12243e18bf31f3a2f3c64280850862065402e90071c9e071c72c8fdb18f210cc2128419186e30cc7c08f9516aa2bfc4bd90310d7219fc2428545029e0f642eb85250a320b5c280803109c22ecc0d681a304d107965e18007063a2f3c042888718362e8c5f98195089e13fc40582d107b102165e1800717961c9c5d1888718362fcc48d879b032a045c02e8085063e138417b81e50abe0a343f1834510321ff406641e587662f0c0038ba3115e306c638800917461e6c18f888718362fcc48d819500ba057c0f2861d1316138436f868b0e8e2f3c21882cd16ca131c41c84e309b6140417782890dc90b363a38bcf1236221c5d1879b112e138c35c88390dfa2dfc26340859786001c5e58727063a126c7ba8f611bfe0aa45d188871836113c13e8a9b0e62282c6f58777197207fc0428f0b0f6a3c8436687bf09121f0c7ce83b3179e401c7278e5918f230dc6198f811f2a2d5419681c71fb6109457f897b20621ae4111814e838f0c74395879b1746221c60d8bf312362dbc29c80f116322a644e28759038e26cc24e895d11ed02165d18887000e01745e18c1b089e2fcc0ca8bcf063a311c218880b05960b34270898b027207dc0f9842914c602141b2821890170dac218803f15051c9e5e18007095e02b65e7888718362e8c22782ff17e6065402e8095015914e65e784310e562e8c4438c1b17e6065458c81b901e227144d9837112ca257449682c70ede2344541855d18fd12be0038bc3063b246c4438ba31836045c5f9885314e22dc464a883c81ab210c4564007979e2f0c5d180071232213c5908c85160a2e4a003cbcf000e2e8c06a8bc1179e001c02e8181063a025405640d582f62f0417f850308620ca464288e70ce2251a056c3290a0610c4535842903e6051452f8a9502ee138406a86030c3a02b2028cba300a219c218ec2ff178101461948a11045a251c40c8145137e2a52003cbcf1786001c0288b7917961cb418e8a0f051a2e8c0af8c85139d0c760288bc317822f3c5bc8bcb0e5a16ac1178976850f0df42e085b080a305ec1438007110e2f3c5d18bc117860bfc5b88329190a239c028886d17ee1b6c2818a2514460d6429c8b77185627145e54051979e221c5e18ba31782) (q (ReplayFast.packedGroup 6 0xe1c23985250a32075c06a808f096e008400f80190a0610c4345815f110e2e8c5088a7114622114497862906821b7447c80510aed012e0c08bcf17822f2c4c680050d16057c0018ba3063e01fc17f80ad00960ca449a8b370a7e157c2d9896d0fc6196c1c3815d0dbe2484357404b82be1a2c05686110c3a24d45e08bcb14be012c00e837d02ea308a025cbc114be140c40c8219141213844dc803b005e0124189830718ce04fc072804b024a07720bac7af029727bc610412590ea25b2025c53f066a24cc025875c81f7239c50440e1927a237a06acaed15f21cda063c7fd04e9030e40c8149037902b61438be480a320640fa8bb31266195c158400997462f040568051141a0b1c17f893d17962f3c002868b000611cc29285190012030c2af8abd10da2e4c3f185530b7605ec3ef891d10d2010c3b98a0907a222b410a82550a162eca061c93d179600244438ba3015a0b1c345815f146617c45bf88c511861bac3748bb50e06207c4c688af0db62c7449a84ef06a221a43878c5b183d01465e58051015a24f45e08bcf16e20014001888717462af455d886d0aa60b1c48887df045e247445c88210dd62a741ee8b2d16262c1a028c00517462d645e7822f1781001600280511786213c48c8887174624f45f98b9317822f3c33280718a460efa02dc54911650016002891b00a2000c30f8385179e10c402d855f14fa10e40bd80fb051a1cd409c815b05ae0b845d585b503de245c34281f50a1d016e0cb8e4f1bd62a2c3c087ad000601440028bcf0f0a3c2c5e1827d14c22d8c3da8a0b1bfe221c218893d1af2319465c8e590c7a277c5d18bf310a603ec0bd849b1f3a187c8038f75084a016c346867f11821144570903115e63d847ed84890f8610644bd8aff16aa3e547c08ab70e9a328c17f8503045a069c5598a3f05b618d202dc4391746221c49e8bf310a61e6c3a38385123626145d5848b02c2056c2a586ed11a20acc39a8b7f170615f442b828f103a264c4ab8b131365004e4d38a4c800b01445e08013179e2f0c17f817b0a460e1430f8003110e0ca402d84310a0628445f0853f00e2157c55e8abb10da14b41dd800504ba0b1a038c051179e148c001801317462f045e1805b0862140c17f817b0652187c443869f05b618d44a3845108b1016e5e082ff02f604ac1c2861f110e2dc4056807100b6157c55e8abb10da0a343f48a41058e26541358acd000a010c34288ad0186085202dc88702562dc403880ad05fe05ec1948523070a187c5d18a3317ee21745ae84a3175614fc0b0815500b614b44778a3f0de6018c0658a0d07fe0fdc16383b3039e077c31d88ad05de052c02180c70a65030e0fc81f50185031e5da826a800b290417f817b065224f429f865b07761a3412e80050e220782048cbd705fe05ec19488c7147e2f64116405b8a8a194a009cbcf1782140c218805101222f04028898d179e004c21c8503086204ac2918bc305fe000c056805b11ea21b445e82e1008604e419d409194220bfc0bd83290862148c1c2861f11ea0efc16d83eb0c6a308a002ca4105fe05ec194853f147e0eec002816109b901c6223829713f6056c5d5405b931a2f0c0568b7100a2148c49e82ff070a000c4438ba3022e2fdc4578b591756128c5ae8a0d02c2055424582c711a228fc2f88b0311aa001458e89d7036224b440286e8802710e45e0812b0a460e1430f80130a8a18a433f80910ca607745bb84a50b7a018c09286ad029d0146028805b0eca2f0a02dc05112362f2c4438ba300b6157c55e8ab115762f0c49e8bf3103a2bb45738af90b8e21fc3b78b4913ee23340b3829f106a0cdc34e8613136605d4389405b832e393c6f58a8b0f021eb450580511e422f2c5d190071eea016c7b0849b00e23c2c4c686cd115e37fc13e8a6116c61ed43df84890f862f0c7ce80c7179e1ae4111814e818f40c4063893d0f3626343a3891b00062e8c5798b1901e22dfc5c188570dc213b44e1876f1366257440e40c79fb6109420c897b15fe2d547ca8f81186630dc31e8e5919721dda038c2f7179e016c510817b1015016e028891b110e2e8c5b88bc3127a2fcc22d8855107a03745e7405197962e8c5e180511232213c5c9881280a3016c0cb8e4f0f222f045e58deb141617845308b6302f60bfc028855f15620ca40388f0b0d9a2f3c2188503142214fc5e085030862126c7ba8f611e421e443c087ad0f6a1efc24487c3156210947ed855f0bc2401c6ff87771972396431e8c3718663e047ca86631f3a2d5457f897b206219fc35c865f0a5a13c404a847708d5014602d849b1eea2f2c52286cd1ec23c8478587911bd617845308b63032e393c5058dff0eee32e472c863d186e30cc7c08f950f021eb43da87bf09121f0c5e082ff02f62e8c8038425179e031c81880e117462f2c5e0805b178629140bd82ff179e031c81884310a06126c7ba86cd1ec23c847858d650f2237ac2f08a6116c6065c7278a0b1bfe1ddc65c8e590c7a30dc6198f811f2a1e043d687b50f7e12243e1898d110e401c5b781b916322fdc02880d51f3a35e402181b310ca33147958f150e9a1e0c6c78d8d102a052433881990b12090c45440d58a0610c406a88ad039e0a1a070cfdb0cc625ec57f8f9d16a901c65e0817b05fe0ca4288804100e218145af88ad01c2309c32d837d0cce) (ReplayFast.packedGroup 6 0x2de405f817917a2000c5d1814e817f03bc5e5898d178601ac0bc8bd1179e02fc0bd82ff023a0ca205fc0ef179601ac0bc8bd117462f3c0bd82ff017e0ca2077cbcb131a2f3c281800317862a84035817917a22e8c092831f089205ec53f867101de04dc0f98bb6824b2f3c2818003178601ac0bc8bd1110e0c7c0bd82ff01de04942af886d1796000c550893d0eea055c29f818102be05dc36f86350506063c1e441818fc60862092cbcf17a22e8c5e580bf06ea05ec18f812514be317431a41578fca13b208ec86d00062e8c443884f109a2c8414683890c4621e40d786a081df03bc2a1811c824b2f3c2818bb6817f03bc05f8813023b1af40928015033102fe2a1855f1025024617c88ba80d7000c5e7817917862f445c288870eea24f4466806b17a22e145d18887087e190408e88e510da215444e86d480d723743948161168a140c5d18091122e0b6c17182e10872187c2818bd1025605dc3a9813903ba02244458a5100d608641b480bf06a6157c1cf411d97a22e145d18887087e1904472886d11460e22048c00302f22f445e58bc315422e144438775127a23345e78b450a062e8c4c6818101222bbc57a86bd073e2f6452d811309e222740ab82331012022423e8a508123000c0bc8bd117862f2c5c288870e522634550893d030224d43ba88cd11ba05845e78b450a062e8c08e81b102ee05ec17f832908622844048853f0abe0eea0d8cba31232213c5c98812835b0f841c741ab810207720d3c4950a59029649e879b0149068e2ff8594833f187c50e41998bee202440b407f86d201fa0cac07d02ed063e1c385b28303266c343417981ba2f3a0bac25f0b4505b66f5876882b312243e2411d823a2f3c0018c0d0d722a1a08ecbcf0006303435c8159023a2f2c5e78003181a05b4111842a82db191c378885310aa0f5a0accb6f08b9055e5da89f281873c2c061411d979e18bc5e78003023a1ad4606414f97a22e14525411d82ae2f2c0a78003178605645e58bcf0aaa0e9c4c68b19121e2f3c21d800317862a8449e887b02de04743b385810fea1ee41c88afd0c490566485872d0f4605ba0abc003150e30320a7cba3179e1afc5e88bcd076e0ed4113414b9e2a1fec7b4414583d607a40b08691140904de5e5887909c224d402e8b030e6e25d416340ef845615240ac40cd927e05b2052c72b0fee1fca001c0030a860292059c08901d102962178ba3014a05145e1893d000627445e785030862250421780fb10f6033404a80ef1652000c30b8a41014a064c097844f0b8a29ac5c6814d016600ba066c003179e267c0a280a50862044c1db813707662f0c4e889131796140c30b8a41085e03bc326887b03260bfc5588b1902f22fdc32d864b011e25a40668a23197a037a0a2c0030d7a2f3a052cbcf00061af435280030c9203bc326887b17822e8c5588bf717861d9430b85f7076a0edc35e819307c21f341928cdd09ee20240e680a50671049635e86a5076e2042077c00301de2f3c0af868b0c2e155c35e831f03261a941db8b2b02ba028a07dc5f30cd6145418140ef81de144c00140ef81f603bc4438bc3127a218207dcbcf000617dc09281930d7a10c407d8c410a060bfc5088329129e02244cf814b0d4903ee00185f70c363c845e586bd1c9e065c6f58a8b0f021eb4505812509363d840778fdb1eea17845308b631fd6185c212899f0d4a03ec5d183b71e1637fc36687b50eee1efc65c84891cb21f0c31e80d51f023e543318ca30e9a3c543fd8f9d10ca2d5424381450ea1052e1db8c02828b40c409bc237029d049607781251786000c5d1851318c104960018bcf024a04c635e86a5076e0ed430b819305fe0ca42fb899d064a331c1f0854f039a0a5c0408526824b000c28985f71782246c3af814917d204c207dc5f512a103be131800281cb0cbc16c40d59e162f2c79086cd0b41033649e879b114a042c55240c784320df43de40c39e2a1fea028cf7500a102b6209853080ff15bc2b2883080a31fac0248f8080973dd43e1849a809328e43d28b9a8007000c5e88bcf0d7202ba002cff91ff61e4c50d8939080e2b545698857096e1cac1a58c550ea9000e0018b79000900262218447101d000e5e58ba31786000c48c884f10262e4a001cbc300122f3c21880050f36000c02480ab096e1d5423980c701990126025800502be1a2c5e18009123605ec3cd831f015a24d40018bcb131a2f3c03f855f14fe1f8c1a287f501862f0c004891b02f600143cd831f00062f2c5e7804b00fe157c3f1881909c229fc118815f0d1602b4308861d005a014402480ef05e603541c1815c81ab26b431840c38a7e086419f85b280ff057c34580ad037224d45e5898d17462cdc58680510a7e01fc011837d09660da40ba839c80ff24d43458bcb103208642708243028a0d8409b81bd0a8e15242d3870d004a11cc61a405183ee1d0c270404b800a057c3458ba302f60c7c0568935179626345e784310006012c6098b370abe1f8c40c8157061200b2025cbcb14be012c00e803b0185012e10c853f06b20df41b4839d029612b2004cbc3000a2f045e784310a06012c05584b714221d54004404b974600140258bcb131a01445e082ff02f603ea028c68b02be0a1c3f189350abe1b6a025cbc1179e10c45e580050006214c42a8181009602ac25b8c050eaa))) (q (q (ReplayFast.packedGroup 6 0x290432d4061979e3d845e580610d9a3c84785806b1cf6065c72782f3001617ac6ff81bd083e1efc2448425200e3fac1a584e30d561acc2748f9d0472002c27384e909c60bcc5e88b2106960ecc44082ff02f62ac42b08af312621a3452082a905ea052404a8c59162d08e67ed8131093608e45e582ff05e62f44338809508d611fc240852d029a2f0a11ccf750f8610643e8818f051605e43278fff18962d544aa80d519a22d8c1b28bfc835b3dd424d8250829b0c7411c413180163e747b08bcb0d9a3c84785806b1cf6065c72782f30bd637fc0de841f0f7e12245908425200e3fac1a583b3160a214442580fb1eea126c3e184190fa2063c14581790c9e3ffc6258b5512aa03546688b6306ca2e446bc40fb97a22e141eb880c80c32f3c1d481ac80172f3c0358d7917223c845e582f305fe05ec5058e7b0d1e03ec6f5825914c20a4c5b18cd104aa05345a2800b1f3a37fc6328cb915b20614158806100d60c92030cf0b0186012c78a805116aa0cb42f49007045e0182005c0fb0262401c212806b02f60bfc07d8f211cf635e45c88deb04b229845b18cd104923c2c61b8f9d05e605345a28bd116e20a4c12a8989064e1a443c68feb06960ecc44084310d3e12a4005851912662894511831315622c645fb8931197a2c542db43139fb6083c1898ad88453280c114424980d60c920a6c0fb049201ac34f8989064e05ec3c68095029903ee1a582f317a22204590834516e20e4c179834506ea2f441a583b311020bcc5e8806b13121a440bd878d08621a7c0058519141e0cdc506828d01f627921c9c3b317a2157c2f4838f960a0cec3794345868a01ac34f8989064e05ec3c6809502990dd6035832486af2f440b4894886970bcc0358999179e3e741ba8357071e17a41248b45200e2f2c36681971c9e35e45c881c71cf63c2c20f8f210f7e37ac12c8a6116c6334461b830d1fd605ec34782ff084a0c4c56c834b1fb60182189cd791bd60964505839280c3140c19483130ae2159c2b6803514be01ec03086dc849302f4035817b0d1e0bfc2188503049e09341248ba108d600d450c438f85e60ecc0358bd113322f3c4c4869111020e541d9837506ae01ac4cc8bcf13120e3c5e5832702f61e34347869f0952289451185191266093c12487ff084232f41c88bb8872b002c2184393997237fc632439184ae2cfa1c7c06b13322f3c4c4832702f61e34347869f049a05321abc06b05e62f444cc8375179605ec5e7868f17862e645cf83b316420e3c05e83451742087444082ff0a0622ec4a589030b8e0e5c1ab839303c10e3e1ba806b05e62f444cc89890d222f0c1d98bcb071e0e421a2c06b017a05ec34782ff0862140c04a824f04922e841a2846b006a15742b281c2845f3fac1174393904628b21c8cb21179e329c4cc88810862002c5a38a23066e216c38e810114e10e3e0358999179e2624193817b0f1a1a7c04a814d8a3210c42548a51126605321bac06b13320c945e7422f9fb6109411741139332044c2188bce86db2f3c218839486cb140c53088f112f2227c3388bb686a72f442af8b85101a150c50a8a1313c90d2e7908f0b186e030c11b4345812a093c2324341931a2c845078a710d261c5c364833f938e240a19ec3b1052d0cee428884b14e10ce680381e8866f2c845118a250d2903ee35e8b2105e62f4434f8a23144a03ec292869512662c94538405b8c3e29041c285230a060aa439c8aaf0a7e08644a7805500b60da4044833c865f10c428182db0ce610a404489a686471af43618bae83370bcc5e8860705f20f840468081043a29a414685c7178502064ce81dd052e020205cc6070a0e0f84197819b16d6267427981dd0d661aac18b85190ec624cc24b80b883370f8417c85070752298c11880871786173c06f819b07860ef4191433186fa308a197c50707b20c963658a52855310c45084263942a284c4c989e4846f3c540258051046d09463e18262841f3c2c7ba8bcb01863c541598c2500a2075c128420982f20a2a101ce131c2a0824107820305510c7622489ca86373f6c189c5730ace2092183c9691632162c2c38cbd10490bce03589e1179d0b8e3ea8422807b291c34c803c85b707f41b6835885b3401c32742d19276250c5ee42cd972a25fa165c98d12110ace51c86cc85630c3436642a9899613445ed429f9ec22a145ff8f891f1613243ed84d3182a289a131c41904c5027e302809e815b086402780ac851f187c54a42899482251a141c49b04d71f145f782518cc6094210ac18f042908ae3e28bef046d089e50588f082eb282c0ba41e98faa08aa06bcfdf041a07a406b818f044d098e4aa825084bf05e418c42559e422f2c3df86cc82973c2c0a542518fa22d540c78c4b042b0a2c7ff8214846f10645aa822f8fa2312c115c18f1ffe089e18c82158c9e05e2106c6d10fa5081e3688ff283df2bfc3e941e995fe3fca0f2cf831f2d075e7c087c6838f1e043d641bd85521eb20d9c7810e6106c61548730831f40c43ec4181a0621e3a0bcd0310d9d055e04d86ee81f303e4103400f801e33220a2c5090289053e006857e826f2d345e840e58d120392003c17b000d04be6408bce824b24ac5ad411d8bee0ee2088cb1b025d0416082855a81f71aa407d41038bfe0832077c5f9022102fe07f810280230034008406b80d6) (ReplayFast.packedGroup 6 0x1c179800b168a19e4342805b17a222043468bcf0c3e2dc45fb855f148227ec5c488010a462af4538838505fe05ec5598337077e1aac1948a3f06b2308c5bd840d07d2122c5d9814480ff283c4c98a710652013c590871706820fec0b9890280ef17fc207405b80d60bcc5e88999194e002c5a28007179e05ec347812b16e2220402d8ac3130e0eb45d0405b979e148c1c28bab02b60a5c64784ea8017002c00f808f0032253c5e74047806a21d2005c00b179d009e30f8327062e1e7449987048017001c01382f317a20bfc00584310a4610e40958503070a187c346885d175612cc0ad815503ba0864044803b009e01fc074400b800e148c34f86ab077e140c218812b004e002c30f82f317a222040bd8af300ee157c43a8bd700b60224116804f07d229445db8103096a12c40bb879d008d016e003861f004e0e141fd82f300162bcc281812b17a2220417f817b17ae0a3c02d8bb710ea00ec02c80b280ff01641fd40778c3e290402dc38500b601dc1f4804f184501de21c812b0a06187c17f817b07f601dc0fb803b0826105c02c80e9011207740ad813f0b6a07c458b85bf0c061e7203bc53f043211e42da80cb0402056c5c489b4804f001c0058bcf0a06187c0bd83850a4610c450883bf0d3e0fbc1f586ab0d66009c2af8a410fd2308c0fb803b00ee049c1fe83350f3a17fc4b34027800e2f3c29183bf07d60fbc281843114220e1417f817b004e2f3c00385230d3e1acc35583bf07d60fbc281843114220e14064843902561e144c6861f02f62c841918119160a0a3c4eb89c710c6308c19789b1007601dc09482d504ea04e43d8879e804f0ca41478c228017001c4cc8bcf0a0610c448b400780d6002c0428bcf00c2401c7ce81971c9e009c6f58a8b038e39ec05e8f0b083e3c845e586cd0f7e10947ed80b905e6001c5a28feb141601fc6bc8b6304b2334461b820f15b232e46ff8c64817b009c537408585e6001c5e78bd101722bcc5c18b7f12922dc40058bcb110228a45118a2506da02f45e5898d004e0bcc0038bd1017225245c48bcf0a062ac44408b7102f60bfc02088ad0aba288c5fb8307010a023c23840bd84ce263458c8c630c262dd465e811514e2209c45587190efd02e6005811280ff2a2c53082591af1001e5e7850300d63d840cb8e4f004e37ac54581c700163c845e5817b1cf601844c690070d9a02e40038f0b083e1efc244843105520efc6bc825914c22d8c66880d5017a01fc40a40bd82f60bfc1948bcf0a060aa429f84251f3a3fac17982391fb606b424c81a6800f05ec17f802706522f3c281800b0082001c3028cc3037607e401f8431077e0f645db846f01e6146422540b98016044a013c027179d02660e881c2804f02f41798bd117960264440802716e2002c1ab8061131a2c84063855f0a062f2c1ec86ab0d660f8405c40c7871e2f4205ec00b05e6009c04c835700c22f2c05e855f0c0a05ec0a4819b0d3502f65e88b7111021bcc5078a0d0d2617c459040999ec2009c7f5800b1e422f2c0cb8e4f05e62f440358e7b084a1b3403090071bfe2a9c0de8f0b083e1efc2448099018e2ac47ed80bc818f02647b08bcb00161b3479081971c9e0bcc03580611bfe06f473d8aa71e16107c3df8489200e2c844c68425004e3fac49880c70862140c17f817b0292297433885710b122c5c14440c79fb602f67b08f9d035a35e406a8b9119a20d945b140999796002c1798bd100c226340138b8506a6019428182ff05e62f441ec83bf0d561acc24c849517860534296406596422f44582880d1096098a030c6bd0d49009e089800b979e2f2c04c86cd1e1610941798061168a2f445b8800b0bd6401c7f5834b07663c8444081971c9e01ac5058e7b1f3a01942af80bd0de6283c50689e51bfe09f46f581bd1536107c5b187bf19a230dc063806b05e62f445b888810abe2fdc2a482ff02f615cc2b885671632248c0138a5f14f62dac04081cd050e0692063cfdb041e2b6465c8c651af101960058f9d09ce13a403584e3179602643668f0b084a0bcc0308b450bd6401c7f5834b07663c845e88881032e393c17f817b141639ec0da8deb06522a2c0e3841f0f7e01947ed827d14c22d8c6688c37041e2b6465c8dff17c501961798bd116e20bfc558879716322fdc49a8a41018e019403380e901c6010c62841b580161acc35584e317960264179806117a2044459083e10173052433880b906c2280c0da837113ce1dfa05cc1c5006a00ec05c41c585fe0254338877f01d2279c19a83710b2d02e61a48a7906c6020204ccbcf14de0bfc00584e30082018404c83a905e62f445b885eb06960ecc5e5888102f602e42af887507262ebc58f886b10de22ac1a180870d960524442866104f607d40fc8245026102e6179834b00c20d5c00583a9074a139c2748bd1168a2f2c44081c505e62f4455e8abb00d605ec0cd80b8838b0bcc5e88b7102f62fdc1f0888501022baa098c6690fad01865e78061001605ec27184e902620aa403f88148263002c27181c500c2157c0988fdb0ae229720e2c06100160bfc0bd8007179e0dac302854909d2298c04482e5129e15ac0e24061979e0ecc1a580610016138c11c84e902f60bfc19482a9029219c404a8bf114f229442ff8177096a12c415a87d684730bcc5e88ab115e62c64498868d0552)) (q (ReplayFast.packedGroup 6 0x3c2c20f826d0bc227e466889df0912390c06a82831ed2030c6278dff0eed067621c89a7033a19ec0ee421580c63e7408083ed200e2f3c35c8feb1ec21e4471d81c51e1639ec20f826d178a37fc11389f919a2277c2448e4316422f0438f8277131a19c43e08a0b07c210947ed849b033a03541358f690186313c0d2419d8c3e148c1c28439134e07741e28055080226c2080cf611ac61e4471d81c51e1639ec20f826d178a2f045e18a4f179e35e40ba89f919a2277c2448e43051219c43e08a0b00c637fc0d28c0b1ec239ec71d89f919a23c2c55b900707c22f3c7f58f9d084a3f6c06e806b01e7052c141408b886219c404582a30906085423440639ac61e4471d81c51e1639ec20f827717862f045e78a4f084a2f147ed826d1332018c5de82f702f6393c5cf8b99194e35e47ce81751c8627e472c8cd113be0a2480382ad183a3c545788c250202358c3c88e3b038a3c2c73d841f04da2f145e08bc3149e09dc5e789991af205d44fc8cd113be282c7218bbd1bfe1de46058f1515e2309403186d70512401c72783e10ce21f040798deb059e263c33e822a8203037415885c7131a2a440ce80cb0c722c8413d895b07b6078427d81010e3a15f451a8a3d0e5d0ac66f582c50162263c7f58236855b052429e89db036908ae7ce84251fb603740358a271ed63fac11540f397ea281c5e780cb0c7228ec06e80f2851305ec03083b50511018e4cc8d630f2238ec0e28f0b1cf6107c5e283e117862f045e78a4f1fb609b47b086711af205d44fc8cd113be12240318f7501ba126c3e187c110b23e74803841900d603544aa8b55045d01ae29189a70919018e7b08d630f2238ec0e28f0b1cf6107c1368bc517822f0c5278d7902ea27e466889df0912390c338899907c209dc5e78a0b177a1f047278dff034a302c78a8ab710b2401c0358bcf07c2266433887c110b2401c7858e7b141638ec6058f151f3a26340bd8f61084a3f6c38f8b211fd603740318f690ff610c4156406b9bd61da44c78f6905623e745f78b551332109421880dd00d61f7451389a7158d0ac60bd8f891f16132426784d5054e180c2ff879d08ad01ae7ed806a855b115c1f986911362272429b423595222e8c5078a0d058e17c411a828c809b013445642a99fb61f0c55b89550cc62e8c8038f691efa31ec0f7818f051605e43278fff1fd6312a153c17b05ee20ec27b8adf181108d64c68235084d0a562de8671060a143c13281511152090c64c8540852703540d6428f87e6271c4d841b5952226346498351174e1fbc0fd8963135206d410d41f18f3607c20dac7f703690a261db8ba084e70fb444b41f1927a042a0dac72b0b31067e5e58523070a0f8412d82970c0e26740ee808308aa051c1d083ab080607c40da82730cf2067a0dac2f1036909ee38f8904829b2f2c1c285c70c3e0f6c146814d13ca1a3442e83b317562fe41ff81551661070617b817b03810906120865484ef2f3c5e283e1179610e433887c103ba096e5e5861f00aa0ec414a42518cf22eca124c08b0ba909164d380c084830bec1204243886219c461f8373043108e64ca89e4821b35e47918bcb059e0432116cf23157220fc12d421586e22d2a106c671012612dc2188468840f38ec54f814484032c0460e41f197960e841d58455080609da0e2c26d036506f62d88c5b0b5d038e50385c701c506ee5e886b9179d069e27f8076821b38ec6b18bc11922069c0868243152e0ab20dac2fb0809069e71d8c91021e2d0c59d870b034d02f66b18bc1178635e405e41a7967a0bf20d2cd6317f62f020cfc05f0945066e338884082ef0c34612840b145d05362e38c8c8227181408941458c7a301c169413f88c23022094c60703b90466604846318ad04565aa8f7518860212089c21f0442181c55581dc810b3f84103804b065a0212081c0dd045d03ce1ed887681c70a3439140d792d22ca44f340cb9642279a063c95516aa0cb43ed86511efa2a1404740bd949e0bf2047cfe1040e3fac0478632817338ec15384071962276c05840b39fc2081a056c20d0429023e7f587d4810b3fac171407f85ee161203bc43d0a3901ae3e28a850832035a031c49b0455016e19882188017269c29184f2800f01ac003817b18bd001e00382f300162d140428bab02aa056c1c2861f05fe05ec5e7812b0a460a5c5fc84a300b6157c3f4819f0a5e14b4575803b009e16f405680630a161e741fe4063979e245c27986ab0d66269c19a805f01d1016e00382f300162d140428bab02b62f3c095829700d60e1429184a317f212b4064815500b62f445b882ff02f623a45078a0d00fe21d4031868f05da1aac0e681df011228fc26084bb00ee1e7203fc00b05e62f445b8805b11d228340428b45000e2f3c29183851756056c095829717f22004064815502c2187c44082ff02f6067c32d836f00fd0226590869312dd02161f08085000e0bcc0058bd116e222044fd8b8900b62f3c2918bf7157a29c410e8679011207d40fc8081075a13cc1e984fd0fad022600382f30016016c5e8888116e22fdc55e89fb14e20874042855f141e2e244c9817b01122f3c40085230abe0bfc4568043029202045d38929075a0dc42e584f281130bcc5e8800b000e2e245e7880114e2087459080890a1a1a541b88929010102265e78523043a13cc1d68080810b) (ReplayFast.packedGroup 6 0x2f3c30f892717562d7421c8203096a12c425981fd02b6055410c816d05b6004c0138a9900ed04467858d630f222f146ff822714c206cc20f8b6319a2277c61b830d1c9e35e40d2811082db3fac73d8f0b1ac61e445e28dff044e29840d9841f16c633444ef8e4f178205ec80384251f3a2f3c5e885230c3e0e144938bab16ba128c0b081551676122c0b68bc51632263438d83d50d220b6a0b6cf23178630dc5278d79034a0c34088c8d915b23c540258f7517a23c2c7958cc500a22d5419687d1031e0a2c0bc864f1ffe076c6078c2d022205b46484247978a090e17b874484830e1430f85b0846f2a445e888e90b8e04de09b8a708177140418080ba845702c451381b4842b2f2c6b18bc11ed23dac7b08a2701ae02c46f582c484272ad461c420f858e1d6a102ce651cce1b4c2c188ed0e7906fe58089f5162106ee42a8995160906d63ee8b32834f126c5f7415189361f12070c0e1178504fe2ff879c826f264c188410b821620a208ccbc11786293c6bc8d631c8605d45e240778b1201da081c0d71ec104060d28bd281f30bdc0a48cd30c0e044c14b808303b903be1f0818d14c62932019c36b0ce21ac425a84b1041a181c03183e1031a298c0ee80330a7e1b040aa81470b1a17f430082410d661f5c0fe859e81cb00cc4ce40e38ce2077421b821311fd02be5a182bb05bd029e130824705d90296016819a81271af4144406386d6069a016c02d037602ba016c063178a09dc5e18bc1089a029401685c705ee29fc1398093164630242318466814b3c2c3c88e3b038a393c1368bc1178a09dc5e1802d00c62f3c0bd8ba305ee0ab440187b50eca37ac2f08e431cb218f44ef85c714fe113450581491f3a10947ed8671014a19c45e08bc300c62f140168bcf05ee1d940bd81490a8617dc3e48c0915c6118c13780690f9a0182052d0071bfe3fac3bb8cb10e9a3c5457880a5174611345e78bf501ba038a052c09316462e9c604813f023220ec53b855d08c609bc0528369043201a42a2822a814b15742188671029210947ed826917e201a43aa8b7b0a3214941078bb30c861972049cba3131a30e42f88b0d046a07842c7895b137a26ca016c093014a1a2c5e282a51e161e4471d81c504da2f0413b8bc300c603943b28deb0bc227e43da8e43179e282c0a48f611fb60bdc0bd8467014e37fc016877704860de41038a9f08be18fc6048489164603e2053c27f050a0812052cbc1178a09dc5e1806301ca024c152815f0eca2e8c226898d029219c43cd889105ee05ec229846701360e240538b23014a2e9a053cc39126204dc43988c710322afc45640a595ca3022049cf0b0f2238ec0e2826d17822f1413b8bc300c603943b28deb0bc227e43da8e43179e282c0a486711ec210947ed8e4f05ee39640bd80a51eea126c05385451bfe1ddc1038cb113be122407c8b23174e302441d8a770aba0da438582190e9a024c78a82a904de1fec0348b7a814f2f145e18bc1179e018c0bd82f70eca052433880ef16461ffc41d8a770b82090c28080a681df09dc5e18bc1179e02945e2806317463c2c3c88e3b038a09b407287651bd617844fc87b51c86401c5058f611fb63fac6ff8777040e277c2448f9d01dd03e68038bcf17463fac7ce80ef931a19c421283e10f8203740ce8292814b09dc5e18bc1179e10c4031893d112203b45e280cd02f60bdc3b2898d029219c40528b23163a2e9c41282a709f6157439080930cdd02960318bc504ee2f0c5e08bcf1746039444880dd1fd619c43e083e1014a2bf42908f9d1c76358c3b28deb0bc2390c7278e591e161e440e2826d13f21ed4803898d14163d8452784251fb606746ff863f0eee122410380d504d63da406182af1af103960318bc517862f045e781490ce2150c30b817f0bee03bc4dd88830c6e1d9418280a701ca054428c8294814f05241348671127a224417b80a7037e024c1378069058201e40768431099a14943aa406384ee2f0c5e08bcf1e162f143c88e3b038a09b473d841f00c603e45de82f702f6393c15685c71f3a200c66889df02020fb435c82151bd617847218e59183a3c545788103131a2f045e78bbd02f60bdc0a48a911542281c5fa8b8501c61e6439687b30e2a15e45b981b505da0d7c112843515ce0fe44c08b6912062a344f582d08207401c35c898d02f60bdc0a483e1084a3f6c33887c102062c8c5d38c09054e1574231826f00d23fac1154103a00e10940ce8feb041d04066b187911c7607147858e7b083e2f1413b8bc317822f3c5de8e4f04da03e417b817b055a200c66889df1f3a171c0318a4f084a3f6c1448d79200e05d47218e59183a3c545788c25046e358c3c88e3b038a3c2c73d841f178a09dc5e18bc1179e2ef4727826d01f20bdc0bd82ad100633444ef8a4f1af205d47218e59183a3c545788c250512401c7ce8a0b00c63f6c36b8dff034a32c4058898f0cfa1f1420c81011bd602f47b58bef16aa040a11bc0dd042a37ac16280b1131e3fac11b422b96f6083a10ac98d0196272c4ad89e482032fd431c8bcf01ba038a07ccbc504ee2f045e782151bd6018c7ce810107da401c35586b30d72263433887c102f60bdc50581491ec20f8473d84251fb610c47f5822b0a4610e44d38013033a13cc5918ba709f23024182855d0ad20da433c82bb01f108ae3c88e3b038a)))) (q (q (ReplayFast.packedGroup 6 0x3da405881a7144e06d4051407f978a024c5e74027804e001410f8bcf0442269c5e2822504462f440528b8515621be450a8a13163201fc3498263161613640b0817b087202e44ce407f800a08941118bd1014a2b6c7b08027170a2ac437c80c51f3a031c7858e7b1ac61e4471d826d178a37fc11389f919a2001410b8e4f1c8639645e08bc3149e06946bc8bd315722adc78a8a0b1bd60b3c4c78f69034e071420f89df091205440528b1904462f44558898d01e2234c7f58b2f040a01fa063cbcf178a10e412d899c817301545a881af03d502264a685d3021213143ca407f814620cc0da4027979e1af40974005804e001403f8003178901fe5e08af7004e00145e1802d97a22e8c3ad844910a621546374005814a00b40138bcf15ee2f4458c807f179624dc4298ba3156206ec5f384311eea1b347908f0b1ac61e4471d81c504da2f146ff822713f21ed43df8e431026282c6f58777040e30dc1868feb1f3a2f040639007178635e40f880b9149e1e6c49e82af1e2a030c0258005011103ce58c8bd1174608d44a440a3884a03f203fcbc1014a2f3c5e28b1900fd00b657b8027014600b45e08bc517862f44001844917461d0452d820e81732f0c49e879b17a22db45d18ab10216223411b40af9272041c05c40a3815e009c05180031789031e5b38b270e01028e0518bc50c2e05fc17b85430bee05243388a4100de29dc1e6400597863fe47fd8a1b000a2b545518132815f2f3c35e802717862bdc5e0879b015e2f145e783af0d4902be5e5816f0e5a02b65e18775127a07c45508bd10fda2e8c58c8a8f17ce2074163810507c623f2051c02715ee2f445e08bc30ec9023e5e783e100d502260288b55181e03ca03fc2f7029209240514049821e02ba013cbcf004e0bdc0528af7178202b45e2817b177a0bb4348804901121af41734049979e01fc6ff80ad1796263401380a516322bdc5e88ab1200e3dd43668e7b1e16358c3c88e3b038a107c79087bf04da2f1417b8bcf02f60bb408c81ff19a230dc1868bc11786293c6bc8317064e2ef47278a0b1fd63e740d28101189e3c54061804b00a201245aa832d021a266435580f111a62cbc10282150162289c61680ab011e172410884bf1bd6040c063408997862f445e587ed0a6e1cb45588b1905ce266439180890be1043617b817b05cd03f65aa80f3865a02aa056c027014a2c645e78bc10ce21f040518bc48157076c0f489990159028e21c813903ba096c4c6819c80ef3c2c5e08bc31c76040455c8f1517a2171c052896916da2a4458c8ab1046e03f403b877b01e1022e5e7852314e501fe35e807e8113284c34b83d680ef02942128bcf0a463dd45e887f1200e38ec0d28cb117863fac7ce8f0b178208b412d8051052e2d5419687d1031e0a2c0bc864f1ffe076c6168c0f021a25845068deb0112013c0a64027978a009c18f817b1551009e5e18e7b0f222f146ff822714c22d8c668807715ee022c5a28f6101aa3c2c0d9841f1e422f2c36687bf09122f4401384251fd62ac47ed8ca71f3a2f3c5e0831d1bd6282c0d687770d7a32e48038ad901e5022e5e18111178a2bdc5e8802715623f6c505813b15ee2f440138bc502722ac403b8bcb0abe3e745e78bc10156401c0cc8afb04621ecc146407797862f3c0ae86ab0d66022c5e2861f02f623ac43c81f500ed022e57b8bd1178a2f3c0138bc101461124146821d168a10e409c81dd141639ec7858d630f2237fc1138a610366107c5b18cd113be3d842448e4f02ba1af48038abd1326293c2128feb15623f6c6538f9d1af2069446c8ad91e2a2adc1418f69131e1da46f58b21011505765e28af7179e028c5e8802708722f04224828d043a05ec5d040a397862f1457b8bd1004e157c3718ab101463f6c505813a804f057457b8bd11332009c440839f17862f1457b8bd1170a22043ba817b05ee229c5ca82ec835b3e747ed8e7b1e161e441138a610366107c5b18cd113be122406a815108322f3c57b81a511b22b640618f69034e2d541178093200d05765e282f70e89009e5e28bbd01462f140138fdb15ee282c0a9cbc3027739ec7858791178a37fc1138a610366107c5b18cd113be2f3c35e900713323e740d288d915b23c545788c2502763d8455b8feb084a06b209dce4f179e1af480389991f3a39ec3998deb1fd60b3c212867d035904465de8bc481573c2c73d8bc50f2237fc11381a511b22b6478a8a6116c633447908c37018601445aa8fdb17961b340d9841f13be0c34025841915ee08ba051cbc502f60bdc1734077978a0c7c0a9815f087219dc521815d03f2028c10c853f06f60da4185839d0b62103409d402795ee2f44013888116de2f141cf89990485009e5e782470d7a2bdc5e8899917822f140bd8027063e01dc5bc8bc480ef2f2c078893514861a2c0af82870ac601dc40c402795ee2f4412389990c563fac5c18b7f0d1a2f3c5b7811717822f140bd86bd0e8e401c35986ab084a3e7473d8a0b027202ac0888a9115322f14291861f070a249c5d58b5d078a128c2ae84b5096212cc0aa89a704320b6c02f8c59004d04465e58f210d9a26344578529022102ae5e28a0b1fd62bdc5e88bc10e8e401c2128f9d1cf605b45e58f210d9a03c45968529022101de3458bd116de0a8405581170c561d5445f88c507bd004e5e28bc102f6) (q (ReplayFast.packedGroup 6 0x1e4472781c7083e1efc025801313322f3c35e8b451ec212247ce8005044a15847ed9007178a37fc1138a61185e334406a80ad1ed2030c56c8bc30f22089c0138bd1170a00245e5898d178211245058cb90eee37ac4e580648097001410b8005004e2f140288bc1044a00245e58013009601547ed8a0b00ed01564c68bcf15222f444cc89dd01e22c64579871b04ce01ac5978b7f0e32209c14d405180261af45e7404b800a085c7f58bc514163dd424d80091ec239ec3c88dff044e29846178cd101aa25545e586cd1e423c2c01381971c9e071c20f87bf09121f0c02590071f3a028c60780c315b232e40d2404b80261af45e7401397a2009c0098b71000a012c50384348097001410b8bc500fe3e745058feb004e004c803800917961b347908e7b1e161e446ff822714c206cc20f87bf185e334461b830d178606943998cb900aa2b645138f150186012c6168051084a03f203fcbc501262f3a009cbcf00fe401c73d80050026085c7ed8bc317823e740048bcb004e293c6bc8f610d9a3c847858d630f22393c0cb81c7178a37fc20f8175034a1efc5308c2f11b212246688ad901aa030c0a88f690832069c5aa822e8027001410b8f6100122f2c3668f211cf63c2c6b187911af22f045e18a4f00fe2f44013801308922f140ba8a610366107c3df84891bfe069446c81ff19a203540a88005044a15845cf87ed1f3a401c56c8b850eea030c7b481a716aa0cb4212808f178a05ec5588b19131a1d1c38f86390d262a340f08b090c1604941c688db126a07ec166408f80aa289c0da8feb015501fe0498bc480ab2f145058dff1bd639ec5de87868027001410b8e7b178a37fc00990071f3a00245e5849b1eea3d843c8822714c230bc66880d512aa282c3668f211e16393c0138197038e107c3df84890f86069465c8ad9084a030c6078feb01f9004e1448bc480130014164801300aa2f4450380270012092c5e0875f000a08942ba8a7d07122f0a02ac0270012000c5e240098012085c0024009800a088c5e780090d860014291821f0442269c2464009804e004c02a8b45178a282c03f86ab0d66023c0098027168a2f445b88bc1152200141128ab100122fdc0b6408f9fb601da03fcbc5000a0884047407782a6009a035ca91141e04da02ac0c9179d004e035800505c2004a026c0570099004e0028217179e02e4218800500d62f1402a8bc1043a282c5e1802718622f444cc82d500ee08940098b8508921dd414680fb073e01fc0138005044a1dd45e88b8502ca229c465407f8db624d40f385fb02c201fa009c00500d61acc3558bc31862266403b8027002604ea05cc00508722672056cfeb084a0a0a009cfdb15e61a3400940898d6e14fc59189ff0b2d01ae5e78005043e0884035407780ee2f3a042cf750936255203fc8a10e0501de35e812e80c302c451380ac804f01dc5e78005043e0b841108061086201fc052802700ee2f3c00282170862088c5e88ab11632401c727822105c2087c7ce8f750f2238ec0e2826d1e162f0436280f308ea26346f5827d1fd63d845968b2f178a37fc5058e4313f2126c1028777040e39643da8cb113be1d34244804b156e25540518c0f0186269c045867b051d01fe4fe8bca80c300145e28221043e2f3c404806080ef2f140138005043e2f3c03f8bcb141639ec3c88e3b04da37fc11389f919a2085c7278e431cb2040455c8f0b038a107c4ef8f23186e05dc0258f15045a014404286bd200e088c4cc8f9d1eea3fac0518077181d021603f8005178a2f2c10f8bcf0442269c12d808a80ff1b343c88e3b038a3c2c73d841f04da2f146ff822713f233444ef807f1e4230dc1868005042e393c7218e5904462f447ce8bcf004e3dd40528bc116322ac44c6808513321af407888d3200e3fac5978205183a3c54061804b00a2028c6168c0f144e238c05e80b0810b3fac05c9007131a029458c86cd1ac61e4471d81c51e1639ec20f826d178a37fc11389f919a2277c03f8f21186e0c347218005042e393c1118f9d004e3dd45e08a0b178635e40d28a4f17a6313c78a80c300a22d540428088817b37ac057ca0b1739021654888e30b0637ac05e8211185a0212044cf0b1e4230dc78a80c300a2012c7ce8f751ec2303c24d811501fa289c0448019015d02e65e28005179e088410f8858815b3dd43d0407f978a2f3c002821f044202945e08b19131a0672013cbc1000a0294013822300fe2f2c5e1879b02de1cb4056407f84420b8410f8223179e269c5e88ba31356148c23d402780fe2f2c0528027000a088c5e88ca7173e2e647858e7b0f2238ec1368bc51bfe089c4fc8cd11e4230dc0e2841f13be1b341868f9d179e085c7278e431cb22f040d28bd31572030c159815101722f145e78093200d02e650580b917862f2c4c68b1917a200141128bc116c22b244d989eb09f627a416880ec817310d45038a151ec23da40d38425012602e45e5898d16322f443f686931fd6182c07e8205045502e66f582cf144e06d47f580fc80ff009c4cc8bcf000a087c110806a804f3e743c88e3b038a3c2c73d841f04da2f146ff822713f233444ef8005042e393c7218e5904462f445c280a5044a2f045588b1915b61be47b08a13018a28542448027179603544c6815100fe03c446987a91fd62cbc1028deb183a282c3bb80c31962) (ReplayFast.packedGroup 6 0xbe40788dff126a319465880c7107e31dc03583290292335c21280031fd629042978b7d103625540588b55144e0cb402887d11efa01fc54280bb021500267ed832900122df402f841901e637fc5aa8c6512aa031c01340ef800605ec17c868d13322e8c5a38ca716722f3c5e18d7914ce0ba4236898d029e03ba0a8cbcf0a0e332a0a7c003043e2f3c560898905f205242ec8a7b006a159c2bd8391038103be73d8003000e38ec6f58a8b04da09644fc8cd10f4e2f3c4c48327043e2ef47278ac11f3a282c0bd82f91fb629bc0a485d91e1629ec01a812b0d9a277c2ff86030382095c79084bf039a30dc02f8dff050e1064632881b01fa32c406380ee829b18e46594147800630240a0c0070281050e0038815028300ac1b1899c827b001c17c80950a0610c4338826f01d21d3c528413b857e0e62012cbcf004a1a3409e800302920be41db83b5052e04ec5e285f70a86000c60c852f0f7504f609e86a5178900960128bc4827b1af45e7413b933a06aa050c0a104dd04e66bc8bc31c76031c60e8779026f14f45154133843e0502097c53d13b60c52086c003000e0c2404a8c57070a148c0958bab0872058c25240098006001c71d8f75152e00240aa85c3054a09047278f21122a30dc60e8065907e31dc0328419021a03ca094c00300760c2401780e8824b29c440740ef816203ba08ccc59029220da087c98d1642043a08ac1c70366065c71d826c822717dc4b5411181ba2f3a087c48f120504365aa808482170c644cc828a82130cdc53840f9881230cc07c410796462c8453d4103935a040c5ed4105922e0cf41ec41038c1e16f41dd41018086166a003c007178902e620480b881fb3fac7ed842518960ce207dc179084a027a07cc41912aa2d54079cfeb084a02f2077c0af12a5038e5d38bb91205033e06788f280ab02c45428a2700a903365f78c4d03c902fe60e82591229012615a8048814b2f2c3668f61195e0a7a051cf21030a02fa04cc0990faa02941458179014610947fe40c985ba06c2063cc6b0556249455c40c587c204a2061ca070eda257a05fcbcb00be1b32057cf2117962a0405740b9883202e202ac0551ef9016e02d8bed00c902f662581ef017902ee0ed80ba817b01fc04f8208817325543e88b5500fe312c05c40bb813e05e205cc09f04bd02be63b86cc80072f3c06e8002810711141108082801f005c0c1800e815b1e441138bc481572f145c88bea814b40040c040a3a0021a0a04fcfff05b102667f08fec811f3f7c3f04089a00e1b6203fd007031d01de803878a80d70c340eb40658bbe075a031c48903ad017e18687c280b7177c3e240558bca3daa028ccc51ed5012e04f8088807f1aac05d403387f62f2a016c7a704a9000e5e88033174600b401f80a50066000c5e0804b17962f0c3cd8bd115622244547893d0eea296c0668767073e183416387f916c229d449b404b8f0a001201fc003006600b400280a5007e26aa016cbc100662f0c016800280672f3c17b8033000a13fc5e2899908622e5c36587448067012c0198bd1014a000c5038948809700cc0018b4480672f3c002803317961e1201fcb89149100ce5e18033178a0014052803f00061dd45e88b85156210c4550800509fe2f0431c8b1b009617c442583d70e4625d41408a6509722a0a025c6bd053100ce0018bc517a2220400285610065006e0ba8bc48013007c00d81551879000e0048bd117462f140048003014a2f440258b6d17822f0c0028bcf07c2181c558829100a2044c07c817b02920bdc3028cc719a60c1440c81f903ba0a5c1be852f0ada09c402f84a3094e14642928bb109821f5c282860880a32f4444889970b8e02fc43e404b80122f0c5e2800317a22f140028bc1007e1d9201cc25b03b900962ac815b043e04f2004c039178a00140128009179d00960128bce807f1814555817b108e0bdc415814307c200fc1b58671086e2a0c3e083c110ea038a012c17b0c0a331c42382f707c21aac35980f9022614fc40c8bb105da0df41b3839d039a074c20e82510b6100260048bc507c22f4401c8999178602940028bc10d7a1aac359860715622c6c0128b6d0b8e252408b8a0d0f521a4c1d985f10c422f2c12d819f070a148c0ee899d0ada0ffc0418a41066500960028607178a0f84031836b0ce213fc218818d01de07741068a830d82119429f81fd02aa051c38382b504a6099430881eb004a2d7a01cc039178a05ec17b82e680732f3c110821f18522f140028607133a063422b8605029200e404c814e8013012c5e88bc500122f3c17b8a66809700145e7811317861ccc5e28005009600cc5e7404b80122f444cc8bc5194e012c028800517862f045e885c711022e045e58b6f125620bc0b4863905361bfc46b88b7116222d41b7855303c2226c2f3857d0e561b9c239876080a300140bd82f705ce044c5e7404b80122f440028bc5179e13fc1b582f714ce093c1268464804f3c54641400997a22204002819b179e00145e2817b0012181417b83e109ee050c07c882b0796016a004c0050c0a181c1b58bc517a22ac427f8377171205a4541855d05ee05241f080631822070a002c00904460012004cbc100960024013802d1785012e004802700062f12004c00504460022009cbc51bfe02ba004c005042e00245e586cd1e4239ec7858027032e))) (q (q (ReplayFast.packedGroup 6 0xbc004800705f20254099867117962f3c3e089a68097140c5e7402f800600245e58071179d00a64d38bce80470084011801d0ce211e2012cdff0159007e0ed87d500fe03ec0854009978a000c00f8009179e10c4281809502f60be40a48c590852050c2ae803503850026004801f16362ac40128111191600a45e28009004a007c3628003179e0be46458999168e299c4c6821f02a2035c5e789890d222b042ec8870805317c419d880e803f000c014801f13322f3c1ec8502803f2f3c01480030096240402e8bc3006a002417c8065000600a45e2804b120200d43468111001200bc17c8c8b003e000c003814902f60be45af88850a0e07e40fa81d5039e0a1c10c808d01d22ab4090813107b1007e4c68b21003e22ec5128a23135d019604a898d0a0610c445d877f01d22a244d087fd0f6209d2025c0290866000c003899d005500be001800702f600ac21980e48053000c5e78f9d0096001c5e2817b005207dc4428f0b1c7600240128dff01920b746bc80ab13f21ed45e1814905f22c5c2ff860300762d0c0888b850d1a02545dd8503021a1dfc72780e91e421d9448a8127005e1efc73d879d19a20b0c05f40619af202ac09c8c1d1aca2a44097404b8006001c5e2817b005207dc4428f0b1c7600240128dff01920b746bc80ab13f21ed40a482f9162e17fc301803b16860f847ed8111170a3dd44cc8ba3173239ec5e78f9d19a226245d289df0f1a2b041938e4f134e04f425f89151e4230dc02f841901fa2d544aa8c77107e22ec60e86d3021d00a61d98003000e2f141f0800902f6009417c811117062dfc645802b03360884590802913322e8c5cc8b47179e2f0c45d806108da240c08785d913d613ec43880cb1802139451e8a350e5e0d42014c003179e001c590802b044219c404a83b30a0610c402583b302f62d242f8893110a2212c5388a6b028600a454a404b80c2007c43a81410451007e00382f9033622ec2818671012a052401a887101d2032c5488aad1476007c0254061807e10c42818007029219c417c809504de05ec1b98a5102860aec42184b1006a00a40e1813f1315011e001867102f60be440c8a3f115a280c01a8140803f157c37940098012007a020c03b03ee070200fc003000e00aa004cbcf0006140c5e7843100120b8473d82d5179e1aac359822119162e147ba8111004a2f14077817b0d1a007c00e802300420df402080030442011c01a80ba808f2f3c28c85230006001c10b8e4f1f3a282c17c8e3b008e3994161823b17660702023cdeb151609b46bc825913f2334401689150986307405180471e422a2c1368d7904b227e46688915183a061405780b1196237fc632404792aa2d54196806a808313cc363885d0a5a2ec403d802909c1007e032800905c239ec16a8bcf0d561acc0018007042e393c7ce8c8b170a3dd40888025178a03bc6f58a8b1c7609b40d98a0b02f60be47f5868d1036200c668832100ce148c28c8f2104aa35e412c8915183a0614053801f0992023405180f10006001c71d8a8b04da085c7278803036633441908bcf0a4609546bc8259122a30747ba80a31e4206147ce82f91fd6010c02080351e162674366898d107e0e0c0238c77143e2c646ff895518a231945aa80a519620cb40ed8061013103c6074811f0ba203c47ed8149036e161c55640f1883202f45aa8955015e02c46588dff18c9029e0bd80031032068459180a7007608644c68155126207b2053c00302f6206417c88ac80cf39ec001817b05f213cc366811701e224d431a80a705f202345fc8067070625cc07440a78432264401d802f014e03a208bc003000e38ec6f58a8b04da085c727817b1036200c0d98cd106422f3c110821f134e095479086cb1e163e740138c1d04fa245205fcc1d004d02ee43a852e80d714bc18d80f280cb00241708e7b0006001c10b8e4f0442087c7ce8bcf19162e147ba8111004a2f140778deb151638ec13681b302f61a342af8ab114de14bc785881b0d9a107c4018cd113be011c27989a71e42009c60e827d1229011e545826d0366107c4018cd113be3e745e785231e4235e405f80268013000c00382171c9e087c5e78c8b170a3dd40888025178a03bc6f58a8b1c7609b40d9817b0d1a05440828f0b1e421b3400480470abe2ac4297881b10061ed43df8d7904b224546ff8064808f002416b8003170a05443668bcf000e087c0828f211e16085c7278c8b1eea04440128bc501de37ac5458e3b04da06cc0bd8dff04fa27e448a87b50c7e011c0328003086206e404a8bc90c6a04a41ac40478006001c71d8deb151609b40128b8502a2002413e89f9179e087c0828f0b03661ed410b8e4f122a18fc6ff86cd1e4226346458f7502222f140778a0b02f60be408b86f31af231946588145008e2c6410981bb14e2025408c40658006001c10b8e4f1bd6282c71d8d7918ca32c40a28047978624f400182211f3a0be434680270e9a399473384c5152e08f445b865b008e305a013cfdb186e3dd4032400980062e140a886cd179e001c10f81051e423c2c7ce8c8b1eea04440128bc501de37ac5458e3b04da06cc505817b05f21a3473d841f1af21efc12c89f919a230dc004800302a23c2c5e78007043e04147908e3b1bd62a2c136825913f2334461b86cd0366107c3df82171c9e08847ce8a0b02f6) (ReplayFast.packedGroup 6 0x5fc00585230d6613f442483ff015e036c2ca404b9796187c1f08a5305da1acc04180a300160e1429180291092078c1fa402b808e01940018bcb0056000c095861f001200bc0a4801307c208840a7899d134e11041c0834f032a05e2023c009131a008e0328149005e004c0018309012a00ac338804b044a053c37a8023008e28dc51d8aad02ee00d465e8b23028d00ee0018b230ffe00ec29f403f80062664529402f979e037401780030272050c5e7402f80060c2404a8139006a05243388bcf0a0621c440a8a5101d20da403a80d3000e061c01f826f01d602d401782191786015c026813d038617fc3eb8bdb11ea03dc22b402f800e19c40a480030612025401781c30bfe2f143ce8bdb0c3a18d209ccbcf0861038e0be8354800b2cd40718004817f004c00380be802b00544d140ef811203ba080c5d9179d01ce080800480db01b403940c38012030a058cdff016102b60568138814f295c053417f89222f3a0bcc2f9147d05de17c80e8812f1aac04b4133800e04ca0bac009100d05ce17c8a7a82e3001c29d413d8e7e213c09e41318c7204c4391416f931a2c84089416d928a11b2094c0090252201a003c007000505a6003800282cb2f4444c85ac8027004c5e8409981322f4200fc01f17a103960728bd0801300245e84125824a2f420a6c14d17a1030e0618bd081db03b45e841638c8e2f420aec6c517a1054e2e38bd0829f0fc45e84145959e2f420a0c6d517a104fe4488bd0827b265c5e8413b97ea2f42098ccb317a104be0dc8bd0825321b45e841278eca2f42090ca7117a1047e5338bd0823329f45e8411793022f42089c42717a104463408bd0821f147c5e8410d87b62f42085cabb17a104265a08bd0820f2da45e8410591262f42081c89517a103ee5588bd081eb2e645e840d7973e2f42068cabd17a102ce001800704422ba204fc35d0aa1023e3388a78811303745e74077927a1dbc466406780ce01da01dc03b036d01de0f780b3011e027c7fe80770112042a064cb210d29029e52c8167068d02161f28bd0807b170419a803c80cf1f741954061969e2f4202ec05300b203a2009c013178a2f2c5e7825b0006001c17c8789133a10e200fc01f16422f2c30f8a41179e0f845e183850a460a3455e89950e2e01544818221010605cc1fb805d009e177429f81e30b6a0764176401f8472007a009ca0f000603ec0098bc500c2157c1468bcf157a029c0338b89141a283c0018999010a0422053c003000e0be43c44067851a08745588041012a140c33880670b86050436e40918416260c4f680e2810b08745e782f90a0e03145378221010e020c3b186930d922f0c3d9893501be285c5208171078e125c279406195ee004c4cc80a70006001c17c878880ab08745e7800b134e0774549837f06e21a5200fc00907b61bf2009cbc5140e000c07d8a0d141e007c1638ba300aa2f2c4c68f21000e38ec6ff82dd01923e7457b8c9f0c8e1b340098bcb159e21345e140139bd629bc020827d112e3c2c4fc8e4f0f6a01c448a87bf051a2f0c436871118e6004c31e874d004d015607d8a0d141e007c1638ba300062f3c57b8c9f17121d5c35d8c4907e60ecc1d683b100aa31d44f28acf126a157c55e87171482241c1c283e1138e2f0c04085dd02e6034202ac99d179e245c27e850b17460be4020817b05de2f0c3488317064e01c42af828d10da0e141f081030e2212440b080d6803f281c0018bcf1f3a2e245298ac1043e124407a801f16aa000c73d80071c7637fc16e805519a202b44fc40558006294c0a88bcb0d9a3c8478582171c9e39ec0038e3b01e230dc6bc80ab122a01846f58c65018e20fc63b8084803f2e24503801f00062f3c52981511582087c24882171c9e39ec0038e3b1af22f2c3668f211e162e441368115083e1efc02f8cd113f237fc055401f9f3a1f2c511801f01f6281c0018bcf14a605445c480f51eea2bdc6bc80fd15622dd40538b99173e015404840b185ba27e405640618d9a3c2c00182cb00c220fc63b808480bf2f2c3668f211e163dd461b805f093501565e78a5302a22b0410f8491042e393c73d8deb1312096419380511bfe3192028c17b00822f2c36680f51e423c2c0038e3b05f23e745e780f1018e32c441f805501c607e40f98b7d150a3df40288ccd11ea12a40588519057101565e58f0b13da27ac0df898300a9007e07d8af71fd6007a080c6a3062a086c5918101036d03ee07d8bcf178a024c5e28cdb15ee00244488ba312e216a207dc5ed179e0edc1da80030766336c21680fb157a000c5e18b8919b6124c5e58a0f141a29c45da884d0e5a044c02188bc81f72f3c1db83b5133a000c66d842d15ee327c072807081e3282c5e240ef9fd6007a072c99917462e1a06bc007010e14d438482790916169400488c88197001c05386f70cea106a05fc0a70c4e1bda05dc62d017609ba039c073155a18b405dc675044a1bd2057c6b30d5612f43eb89330cf219a409d40a797a208942d48008814b07240e882ec8147096c14b40a195422562005c00b179d026644880090de900de0328e3b1af202ac48a8a0b027100360068015171500c61d48037032200c204bc50b060501fe5e880090d4d01ee17c810680e32f44004876a80d704145e740678ce2157c1468c45161d01960038002805f025c05040098006)) (q (ReplayFast.packedGroup 6 0x274017801300c6019c4c9852300ca089417c8b21015201cc037800100ea023c30a818b0cea2f1417382ed07c2096c0ee8081010e005401a84a1037a077c557801d0066138c02e8218817700145e240a980060274017806300ce20044c982f901fe27942af806d003e2f1201dc003004220040318067132600bc06e807300762c84349871701da240a01dc02f00260244032800517890086001809d005e004c7ce80a9133202447ed806700c62f2c2a98bc315423c843ba80651cf6001c71d8d79172209b40048e4f1fd6109436680dd00e6008435986ab13322f2c5e280030a0e027401780dd00e60874009809100ce018c2a980651786001406289e501a600542af838b093e128419a852c80432f146ff80b1000a02ac6688b2101a61a4c38b80e51aca240c01b89bd14ca0084785802d186e20fc0178c770076036420c81a7017502a60018065044a294c5e2409d83120e8c35e85f7013a0ed42a685ee813b2f14001809d05d60c9c18b819301820e8c5e186bd02da0024187854307c20a5c0ee80a9002a24cc245854b07750306001822500ca29b204ec003076e1af456240358006001c17c8221010e0272011c003004611041ad401d8006004c4cc8091003a2f2c006861f07c20dec59080c107ee0ecc5df827b1206010c5e7800305f200d427180de81772d5405d40f988820d3a046c0030d661aac003814905f20864046826f0f9e0adc3eb89330345025e001866d0c02025a07bc06910a200240098061015e2c844c6876f01ea218c48140f5801227a44f582d1119a13ec55186fa81e7000c17c89cd147622ec21040ef80060d44481871d0a2e217a076c9c70d921af424940eb80060be44cc80ea802700bc0a4801281d705440424045808a1d2a020c041001901de06d80d100ed006602880188083014402040e980a20592072c0510225038e028816e81bb014409d40db80a21cfa068c05101a1035e028810a81a7014409840cf80a204a2009c0510025032e02880ca803f014400f406180a20182004c051001103360288124818f01440a640c380a203e2013c051004d02e602880b8817f014407940bd80a203f205dc051017902de028815c816b01440a940af80a20fe204fc05102e9026e02881448133014452a409380a204ba048c0511291023e02888e881130144093408580a2047a03fc051022101ee028897c80f301442e68bd080ef01442d4407580a2043a039c051021901c6028808480df01445d4406d80a20422034c051020d019e028810480cb01441cd406380a2040a02fc05116ad016e02886f880af035c028c0dd179d01360d38b548093012459d401b972209b44fc8803026e006a023c0cf07fd00867b0852b146a108200cc00f004214fc00c855f02920034427873f008e047449a83bb02aa023a023c00f004214fc00c80d10abe0524006884f0b26165433a804704622ea44268bc2808f05bc49a804700120eec017815b03ba0e6c10e812112f9011e1ae80b7032a0862010c019001a008400c800d109e1cfc08c891f02822f0a010cbc301a2042c0018bb5109a2ea4184893d0ede13b404a8bde80331cfc017813f001216a2007c08907362f0c007898d00061cfc0178047001216a417f80d10216008400c8007011a052400980bb00da0af403b8061058e1d2c3d98414808f05c4001400f800605c40018047044a05a40468bcf00121cfc5e58019004201440a4830901760af403c80690a460e1402b816900320084028873f000602340a48309001202ec15e8047044a2f3c026855f178624f403b88cf00c2058410e800f052d015e2558bc3127a03b2028c149002600ba026c02f0b520022023c0070006023420d8670808300bc39f80fb16ae01c201dcc7700b500d65e5808d010e091410c402b978a019471d8dff1af202ac48a802f0006307401b8e651cce1b4c6b288ed0c3226cc09681be8053018c5f6815880470f84416400d979e008c00282e117860194017814901ba004c002800d000601041f08309013201fc33a855f02160344059806f083600ec04d8645058e264c5d48623043a29040ee809f02f1008e06e802f0292004c002800d013219d400483e10166012c4c68022801b1cfc06e8bce800b000c0328a6f1e160c240a484251fb638ec6f58a8b04da06cc5058e7b07c205ec020802f083e00a44cc800d178635e412c89f919a2277c01582250446085c00980f5179e035c7278f9d01262624236832700961b344c68101043a04ac0b9807b006a038c7908603186e0134001806514de3c2c71d8deb151609b46bc825913f233447908c37131a1b341128223005e05240098217001225f4184817b17862f3c23683f91f3a393c0d9841f13be01047ed8a0b0eea03b408b804709f600140fd81231bfe31940288903018e2a444e6811b107e35946198c7300b60364419816b083203345c7806680a3000c53784fb17861dd44c6877d136e046c4b18073018604d4433851b13a61eac39d829d11c2135c392404d81223dd402f84191bfe3194063883f18ee25545aa80ef00a210c2014c02901ba2f3a025cbcb014605fa023c47315422f2c09589a7133a1104275402b82f602240724029979e000c0238bcb025600bc0a4817b061200ac5e5861f0012000c009806507c2023405f80bb0abe0adc0258221133a08fc01484410702) (ReplayFast.packedGroup 6 0x83870036000c00c80048007003400b8004800300040078bc50006314c00240038022005427a8002800300740098001178900160058009000e00140288162801f003c29f401d8016001c0498008803701fc017401990aa001a009c0130b6100060af8000802f214c00340158016002400380b70009003e007800680271a2c00040118612000a006c007005e002406d80710199002e5e28003000218bc5e74009800a001c5e28019179e0004001862f1789001e0008bbd178900165e58bc516f200065e78003178a00bc0048013000201ec02f80151796001c006899905f2001404a81331476140c4e6801108620324005823100c100565e28011178a001401780090026000403d805f001a2c84079400780060be404a81330a0601aa002cbc5002200bc0048013000201ec02f800d000600145e58f9d0d9a3c84785809d005e0024009800100f6017c7ed8e4f1af22e4408a8bc3000e38ec6ff80b10f6a1efc00a8e7b19a203540148419002e000c0028bcb1f3a027401780090026000403d805f1fb63c843668e4f1af22e4408a8f0b000e38ec05887b50f7e005473d8cd101aa00a420c8dff178602d46b280370296069c5aa801c802f005c31c8d65006e052c026801c802f00145e58f9d013a00bc0048013000201ec02f8fdb1e421b347278d791722045478580071c7602c43da87bf002a39ec66880d5005210646ff80ab122a0b2c5e1806f13c6005c05e842516aa006c0d38775014e052c05082008023000c1f0801f00220a5c400401f8006007c359802f0012004c000807b00be19d4075805b0abe269404b8a6f0a0e2f0c17c8bcb018e00f40a48590803f000c0048013000203ac02d80d101ae00bc1f08a6f0a0e2f0c17c83d90eae05441d98a631796294c1188087018e213c022401d9fb602f44cc80be80373dd47ed8feb0172126a00bc003005e000400489e3000a2f2c00a86911311005604e898d1786005400180131786033c49e8b21131a000401782f900121dbc074816702ae03ba00ac84d01350016002802f0012004c000807b0cea00544f1855f07c2187c12d80a3148202cc001802f0012004c000807b00be0e144f1855f0a4619d44d381dd00161ce407c84fd011900560018005002a294c560821f00950016001809d002a00145908001005e00244c680170006263400a8005005e002400080d712b601fc4f189c107c206a428b806a802f005c119884b01a2038c4f189c7158205fc48189a7052e010c5a94017813a263400a8005164200bc5e180170ede07843498717067e038a00bc015000a00040178bc3002e359403c8c88802f000c00a8e7b000e38ec7278005016233446ff8f0b05f2006c01b822115a2021400b401b8006005473d80071c76393c6bc8bc3003633444c685231e1600bc0048013000201ec03480af05f22c846ff803715a2005c4cc8057010a087c4d383cf011606445a9845700862e5426f81cb1205001601780090026000403d805f0009005e0018f0b1c9e35e45c881151cf6107c0038e3b1786006c66889df0d9a02744c6802f0012004c000807b00be3f6c03480af01ea3e744f880f71f161b2406189d513ae29947ba4015800202740178bc30026002402080db00ee027c06b8015109a0f9c4ec89d701c10056009809f0abe187c52083e1070a2f0c0208089001e148c00a853f008e013c4d3803300b2014c0734015800600bc004801300020f84051825b0c3e0e1404f80d70abe01045908077178624f41dd85b90a96097424581e1002a0152000c0031786019c01080010046007c04e802f1f3a1b34009809100e6110400b8035003a019473d8063000e38ec6bc8b9104da03c472786070a8e3c2c5e2800d004a32245908055122a30bc6ff8d651e4200b466880ad004d008e0328225007e2f12010c03500ca08940108999069900860018035003e00740108bc507c2077410e807300ca001c1128a5300ce018c2a9802f002602440068323165e2cb473d8e3b1af22e441368dff01560634004809905f21b344ad807f13aa3c840168023006202944424023978a027401780130122003459080071c7635e45c8826d1bfe02ac6178cd11c9e3c2c0158f9d004d0086031806f043a07741f08bc4803f007c01a8020803f2f1400180010882008c0318225013a00bc00982f9010a024401c855f00da007c006403980060194112809d005e004c17c80850122018c033899313ca0012011cbcb006a008c5e240358006089417c8007010e18b4222808300c602740178013178a0214048800d006a157c03680d70072000c00e809d005e004c17c8225178a0214048800d00c600d406b869300de019473d80071c7635e45c8826d1bfe02ac6178cd10106021c3168a530d561acc02487a7088a019c5e18e4f0aa6031c6b280370f6e2c8407187171f3a00ec00189c71002240a01dcf21004e104478540399796148c1c2861f00fa115400f40358006089417c8087178a00bc00980850012032a010cbc507c200e200ec01d00c60084037821d052e0f845e240218042018c033809d132600bc0098091003a01945e2800507c2028c06e89e480430074222844100ca08944cc834c803b0194112801d007e2f1200ec02f00ca004c04880bb000600ec0108801070a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040020000080400000000000000000a000a000000820200044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040020000080400000000000000000a000a000000820200044000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040020000080400000000000000000a000a000000820200044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 45, 53, 59, 85, 87, 101, 103, 174, 183, 205, 218, 230, 235] 0x840040020000080400000000000000000a000a000000820200044000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
