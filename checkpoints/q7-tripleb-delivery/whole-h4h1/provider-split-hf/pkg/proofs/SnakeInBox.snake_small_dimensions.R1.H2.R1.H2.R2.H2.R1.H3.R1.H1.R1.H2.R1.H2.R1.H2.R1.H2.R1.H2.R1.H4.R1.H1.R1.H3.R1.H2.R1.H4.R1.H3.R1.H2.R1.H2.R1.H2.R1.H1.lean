import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xe615429813) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac33863) (leaf 0x129822))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x11018f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642b819) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc59833)) (.fork (leaf 0x1ae1642b847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da374688cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0x15224444809) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1da1b43284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e460881)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722d44c839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3785f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1422744c821) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2ec4e89b)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c4578a9)) (.fork (leaf 0xe616c29813) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16228448889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b839)) (.fork (leaf 0xf617c2d84b) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3bc758af)) (.fork (leaf 0x10817b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2e45a835)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1de3b4758e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12222408809)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623c45883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d855) (leaf 0x12589a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x20220430841) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021e43b839) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c32863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3946a8c5)) (leaf 0x1de2fc5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4578ad)) (.fork (leaf 0x1a616c2b853) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a224447889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf61742d853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2844f88f) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae15c29847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346288d)) (.fork (leaf 0xde1a433863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee1cc33863)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1d42a815) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d439865) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1a432845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x2022043f841) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b435865) (leaf 0x133836))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642b855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ee1dc33837) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x10f19b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842c851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1742c855) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1151c7)) (.fork (leaf 0x1ca19431845) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a625449883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1722dc4c839)) (.fork (leaf 0xf616c2981b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021f43a83d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744688b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (leaf 0x17a2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62d459893)) (.fork (leaf 0xb215c29847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d432835) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x6d05a)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14624c41803) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43284d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642b849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021e434859) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a432829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2844e81d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0xd619431843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23646a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xe616c2b853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b23544c859)) (.fork (leaf 0xf61dc39833) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e4748d9)) (.fork (leaf 0x14224447889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d88f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1642b817) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc39867) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4b893) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b42682d) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc32863)) (.fork (leaf 0x10d1a7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1aa1742a815) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5)) (.fork (leaf 0x1aa2644a893) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xee19c2b837) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d88b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc578a7)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1642a853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae31c61847)) (.fork (leaf 0xea19431825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x340580a012223846010) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc54839)) (.fork (leaf 0xf616c2984b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2e45a835)) (.fork (leaf 0xee15c23817) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfe1dc39837) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1141bd)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3345688d)) (leaf 0x17a2c45688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ca1d432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x6704e)) (.fork (leaf 0x1aa2744a815) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642b819) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021e43a859) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2744d81d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c631461883)) (.fork (leaf 0xce19431823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c437831) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1a233c668cb)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe615c29813) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc31833) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x110a1f)) (.fork (leaf 0x16224446889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2581b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23bc678af)) (.fork (leaf 0x10317b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43584b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2e45a895)) (.fork (leaf 0xbe15c23817) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc33837) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3746684d)) (.fork (leaf 0xde1a433847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x14620c11803)) (.fork (leaf 0x110197) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623445883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5702e)) (.fork (leaf 0x16a2744c895) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742d81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2022043c841) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43b875) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2744d895) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023045f8b9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10716f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1642a845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0xea1b434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc60881)) (.fork (leaf 0x1a626c49883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1101ef)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ec35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2d44a835)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c4b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (leaf 0x1da2f4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae1642b853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3346584d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18628c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b819) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2744a81d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c634c61883)) (.fork (leaf 0xe619431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61d439863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb615c29843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61d439853) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x12223c46889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642a849) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3686b) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e638c59873)) (.fork (leaf 0x19224444809) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd219c32863)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1642a815) (leaf 0xb8569236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x20238460881)) (.fork (leaf 0x13a2644a893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021fc3783f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda19426845)) (.fork (leaf 0x1c629c51883) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842f85d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec4f89b)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1a61cc2d853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61ec39833) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea19431845) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a22c448889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf617c2d81b) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722d44a835)) (.fork (leaf 0x1ae17c2b817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x10b133) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1bc33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xfe17c2d857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19626c45883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba3344e88d)) (leaf 0x1d22e454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d633c658c3)) (.fork (leaf 0xea19422825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x6604c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21642b849) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2744d81d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19631461883)) (.fork (leaf 0xce19431843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc56891)) (.fork (leaf 0xe615c29843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61dc39833) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x14224446889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc5a839)) (.fork (leaf 0xf61742d84b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1941a825)) (.fork (leaf 0x17e2844f81f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xee15c29817) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc33857) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3346284d)) (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12620c09803)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11e23445883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e3346584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x10c145) (leaf 0x87)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742d84d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2022043e841) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215c2a849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842c821) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e22c457891)) (.fork (leaf 0xb215422815) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7c881)) (.fork (leaf 0x13625c49883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b839)) (.fork (leaf 0xf616c2581b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d452835)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x13e2744d88b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2744688b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3544e895)) (leaf 0x17a2b45288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c29817) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239471865)) (.fork (leaf 0xfa1d432855) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x79072)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea35469855)) (.fork (leaf 0xe21b43282d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642b849) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a2544681d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c632c61883)) (.fork (leaf 0xd619431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622bc568a9)) (.fork (leaf 0xb615c29813) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x16224447889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2984b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1131ed)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x14227c4d81f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xae14c23817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea39462865)) (.fork (leaf 0xf21dc39857) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac33863)) (.fork (leaf 0x1161a7) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x10e1b1)) (.fork (leaf 0x1aa15422815) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219422825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x85)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4768b1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe15c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842e859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822c457891)) (.fork (leaf 0x1aa15429845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e61cc31833) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca1d432863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13625449883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f22e45b899)) (.fork (leaf 0xb614c2581b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e27c4781f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae15c23817) (leaf 0x11f88e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xee1cc33857) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde19c23827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2444688b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2bc4f88f)) (leaf 0x1da2f4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ca1d432825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba35469855)) (.fork (leaf 0xda1ac2682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021e43a839) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744681d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3ac668cb)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x10e1c5)) (.fork (leaf 0xe61ac31823) (leaf 0x12a824))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1a224446889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45b899)) (.fork (leaf 0xbe16c2984b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x104a07) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827)) (.fork (leaf 0x13e26c4781f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc2b837) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1a433827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x18620c21803)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19623445883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1722c454889) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d439835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xda19422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5b036)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xba16c2a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d479873)) (.fork (leaf 0x20220438841) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635469853)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43b869) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba354668c5)) (leaf 0x1de2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c457831)) (.fork (leaf 0xea1642a815) (leaf 0x11b806))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x116a2b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e470881)) (.fork (leaf 0x1a62cc49883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x114a27)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1dc33857) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3446784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2344580d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee35c5b897)) (leaf 0x17a2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea39471865)) (.fork (leaf 0xea1942a835) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c698b3)) (.fork (leaf 0x13224444809) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1942682d) (leaf 0x134838))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21e42c857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2744681d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235464859)) (.fork (leaf 0xf61d439833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x9fa12dcb35038e03cc02881e08113116c044846084b30cfc2ac42579672095625b8b3284a72cd426e825180ae0eda127c79d01e9091659982b3056a0ae407983df048a2d12121c241048603ba126c1c9007e03ea123c8bf1186010c07d4245966616ac1f08394847f090c040423b926624d407842398ad615b407942338a1e1434077422f93922cda116c2b701e508ae04980f8845327fc50280f4844b09fc5b3828284431704599421d8ada05b42a0421b8ada05b42a14219867e2cd210bc3370ad608562b18b8f0ab9084e087856d02da08d40d2405f80be1be459a41f99f1e3e440fc8ae3166d079659888c503c9084659888e1107e22ba107cd731b1101fe6df82bb1b8101f603e807f04f508363df887682273de40898f7a84173b6c2388edc84132dbc09442079d5a3b0a102cf1502223c5a101cf9b0405045608a8fa4840704547d142018c4a2e6c30d41ff893e2ce20feca9314c107ee7a5856f1e9907e67c786411f2104567cf81151f4107de424884701e107d65dd849e81c3038407841f391022fb443c41f1893a2ce20f7c4a1167107b61f784a483d722c459841e98abe2eac2b041e5907e22c20f0cb3503ae2ea41dd41d7877e2cd20eac83f1675074e30f8b3a80ef14f42a280770ad603ca0e8cb3b106e2b8456441cf88de11ac07941cd89e2189a0e5c40f082203ba0e4c133026a03ca0e3c3c5079603ca0e2cfc11fa1050e0a18e208387050c70f41c1828638720dfc1431c35045e08b8d38837b045c69b41bb822e34d20dcc1171a6506de08b8d30823f047c69541b5823e34a20d5c11f1a4d068e08f8d248343047c6914121824234320cfc1211a1506760908d08833704846834199824234120cbc00b19f906560aa8caa83270554654419182aa329a0c6c1551949062e05f8c888297052c63c4189829631da0a8c15118d5055e0a88c688263316c0ab8131189905ee0ab8c4882ef2ca40c6417589722ce20b1c0ad09ba04920b0c80317b220020adc40701dd054e59a85d3028b0cfc1db406b80d603ba0a1ce150002385a09ecb3500a20efc01d8128804f0494013812a824728d451b80f0824334040858d02823f347c69087c0823b343c5c48d10822f34b40878d2e820f33bc6768b81198903060838cd88017002c6748cd9022e002c0a0815519d2030464d8cab197a002c0aa80bf19d203046758cd119a6331465c8ca902b6326208bccaf16fe32c2060ccd919222dcc649400b82c203040aa8cad0282327c0a98c8f029631fc08b811f0242048c09e811d00163f3c7e68c0e8017002c60e411d823a30aa09ec1431869048e09e8c428243048c629411f823e318a08bc14518e103060aa8141017e052c0a88cc1198632bc6588cab193632746488c8b18f231ac08b81310242312c6268c471876030461c411798b6045c62a416182aa050405f8cd519ae33140ac8cbd195632740adcc8919022dac6414159998a32bc5bd8cb082af055c61b80f71871055e0908c3a82ab32840868ca2828302fc0a98c8c817f05540ab81410262048462e8c5f18ae312c6268c47187602fc61c415782a231b20aac14b18f5054e0a98151028a31ba0a9c14b18f90546632800318cd052e639810918e9051608f814118c1047e091811f18a1048e09e8123188104f60a1813d1865050e0a181451f9a3f2c60641458016306a0a1c11d1851050608f8131189d047e091811f187d048e09e8123186104f609e81411f963f2460541418016306209ec11d184d04c608f81211879047e091811f185d048e09181311f923f1c60441318016305a091c11d1849048608f8c2d0242048c7e28fc31809048e0058c1282430474610411f823e04847e38fc5180d04860058c14823f308c08ecb29183d002e5928c10801300245e8800a823300245e7800a822b00245e6800a822700245e5800a822300245e0800a800f00245d0800a800b00145ab8006821f00145aa8006821b00145a98006800700145a88006800300045a78002821700045a68002821300045a5800281ef00045a4800281eb2cac5938b4281e72ca45928b4081e32c9c5958b3e81df2c945948b3c81db2c4400540eb961e002a074caa70015039e47c800281cb23c400540e38f92001a070c71d00050376383800681b71b4c00140c38da2000a060c6cd000502fe3658002817b001c36080048177001c35f80048173000c35e8000816f000c35d8000816b0024357800a81670024356800a81630024355800a814f0024354800a813b1a7c004409b86aa001204cc3530009025e1a8800481230d3c002408f869a0012045c34b000902261a38004810b0c2c000407f85f2002203ec2f7001101ee0d1800480f306840024077833a001203ac199000901ce0cb800480e30654002406f83260012036c191000901ae0ad800080d3055c000406782a60002032c0c30009018e060800480c302f4002405d8172001202ac0b70009014e05a8004809b02c4002404780e6001201dc071000900c60378004805f01ac002402d80d20012015c067000900a60328004804f018c002402580c20012011c031000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc466cc8db4840b08146c441998332359214fcd4b1ac909de0cc8d5e84e7352c6af427184de09dc6e3426f84d609cc6d8426b84d609c46cd426b840a09bc6c54205836e08146ba41b7833206dc6b04199834206646a6424d80360064065824c83f30fb44c4899307c609aa0e2c815046a0a7a0e1cb3111ca1d9445441b5953e2a1a0c7c68f031d04c609881b482f704c466e817b038a33d20d0c1310342070c66f4113822607e2187cf491ea90c367958f3883773be40dd430b9dae3bb2184ced91dd50c1e76b8eea860b3ab476243039d0a3a6a180ce871d350bfe7438e9c855706c473740079bca001a14dcde7000d0a5e6de8dd0850f36ec6e842859b7a374a141cd911b49002e0058d80837b002c6bf41b599ba0682098c1b5026232da0daccb3199506567d48194833f3ea47d640cd819a35a20c0c0cd1acd002e066800b1ad5052e0c08d4e819b0a0c0cf81bd036a03340a58d1a850706046a94281830235420cacfab032904567ce811483f33e2c0fc427f9f0e0aaa089cf61022506fe7ae81be83773c1c0dd41b99e0a06e20d8ce31036106ae71781aa834738b40d141439c52050a003cdf7000d066e6fa819a831b37cc0c641899bde062213bcdad04e7365c138cd8704df35c4102cd5d036f06646a441a199e605ea0ccc1c5040a06dc0d08d1319e20662102cd3b1a79071666d81c39966331a0abcc4702ad07066228156832b07040ca82771f6d06560ca8fbe838307140e082771f6907060ca8fbc8227044c7bb827f1ed9044e0898f80837f06fc7ba827f1ed506fe0898f7e837706ec1408f128377081478f41b983720a0478841b9840a3c720d8c1b1037209c471f41b9850a39320d8c2831cb506ae0d581b104e238f20d8c2851c9506ae1418e588347068c0d582711c7506ae1428e4883470a0c72b41438286068c1388e3883470a14723414385063952003c143000e0a6c7024007800e384a0cdc1c303360a6c701419b800e38420c6c1c1031a0a6c700418d800e383a0c4c1bf03120a6c6ff4189800e38320c0c1810376033468b81aa830334ec6a0417b82f606e40d1819b1a2905ee69d8d3e82af063413782730312055c0bd828682eb3bfc0ba8efc824318cc321863f0241057608581b10302057211fcedb1dba098414b41599672102426a8158810304240438080832f2b7c5728ae1032e151210cca95152608642b14061821208fa026c061009a117a17ec46516e2117a045c08b013215020d2c10f0ada05f410f816d03490826104812c821b22b459840c5821a031217dc42d166d046608c869a85f3129459c42f789462ce217ac8af16610bce4558b3082ef1f040bb400180020c32178c10b02b90bae2158b368223044427642e982120202172c38d166500ce07b803285c70e2c59942dd821e069216dc10b0f4d0b5e1c98b3285ab0e3c59942d387822cd2168c3b716690b365668b3a85932b1c59d42c791622cc2162cacf16750b065658b3a833b2b2459d4191915a2cc20a8c8a91661002600486a6819b06740668cf719de04ec67640d381a62ce2066c2c1032203340a88ccb1966063413782730312055c143817b188a2d7462342c1832233146648151019b32bc0668cb0857f0db41ba80ee81ab035c06a80ee857b35b44078d6e85770fbc0e78436856313ec07742af819604e407d42ad807603ca143c28718b107e60fc8f94855707e47c941918322338a139c273190909be1378c94808f06b40d7815a80832ccc0208047071d091615b82b5166603cc18e8245072904be1b1836706b604bc52e42a99ede17947b842a79d120f3474542a59b7e222c6e042a39db627c476e42a196660e34045838e853f207411e80f5000a03ca14dcdfb023e37e214ccdcd1b7e37045cf429793f62d1a148cb39093a2de4253428991ca22a212ccb3304030e545ad8390832f0c8459b419394e6099a0c5c3ef094505662518baf0939055659a835b09b2096a0a0ca9304762972097ca93166904a618e856b0a8104060808b5b01f9048656589a7166d047e59888e8823b080459d4117877a2cd2082c5e304b1036607b86d4818304a45b8812e817f3a241ee8e8a801704741448117023e052c68e81210326062c00580bf0282055467e8ced19fe32bc0ac80c1195e33b406c8c808183322464e80c1195e33b40828c90818332ac64c8ca9197e33440608ce48317062c65c8197020e33320c9c197020e064c6688ce7001633fa144cd3b1a8904766ab8d55051204746a34289829634640da81bd033f34ec6a1414b833e0a240c88ce70296064c669428999f606446708cd919f233bc5c18cec8323052c6678ccd02b205460988cb4829704c40c58cba826306441448291029605441438130852309cc643428984de325a143cc5500be315a003ce07000e3822142ce41000a390a141cb331c9e39441b38b3885033c2c2708f0884ff3d941108f6683f307e47c886351f1d07e60fc8b3a84ef3ec408c8fb2832b3ee40048fba8327062c65f819504de050464d418b832609dc139818a84ef09bc64c42739902025464142719c6a0d04719426f992202bc649426b81ea0434079426980020d7c18b830c84cf29945fc8a5e84cb095c49b81fe81c71fe407187fc84c70fb41f180f284c33b6c76e820b14062cda12fcb3b158e2ff4566415b8806056a12ec06500c2)) (q (ReplayFast.packedGroup 6 0x6c414d40078362001a03ac07506b906ee0dd80f2865f23943fe4001865e0002213ca9314b910960c3856480ab119402a845a8847195c33382cc881b1bdc3fc4081849610340548080884305bc2b68542883f0a8c763437d9b9a0a64152837c87af1bbc1eb40e38dee239407141319d12264c74540bf9d123a2c05f8130881f1bbc40587fc82070234081438b8716174c039c0730ac50f1e598883f081d007e046801e8573061c1e342b385720acc5a24117966a0b4c5b18116883b2cd42f1805b05a1028609980a088370cb42c38a64883302b426a845a836337ac1708de8819b06c406684171ac503360668d7a882f35b46b78b971ab1105675083ff1d3d104e1208505076109f604982d904fa10465cc827a881f2cc446f815081e31d8c3b280f0881706142ae44019a8e0a7c6bb8d79044e356413943ff88122ce21fecdbf059637021fdcadd05890ce64708150852f29cc52f4285852e0a146df8dc11b6e2e7c6d44015802200540ad833909a2116a162cb3b033a2fb416243618ec61d9409141a3839202820c6c18d034506060c08d7a836303346be41ab83560d840d88e7087ef06ac73643f5835639aa11fc20b166e08a440d8817047d0cb62f28b351531057e59b863f065902260af8088872b0b641ca43f395262cd419f85e50ab10fc659c84d106b60be2047c08f166509a62798403067a09a216bc2d716650a7e140829e87db2b8416043eb95f60b021f3c5030a0a03ba1f1c83503390f7656e8b3a86a7237c41f835283733bd40dc41d1967628dc0e843db8dee1fe21c3c82f070d0f664d38b3a87af202c3ff430d80ae04b2102c4fd09fe03ba0dbc12b16c204b20bac175061904060db8205041e089c6ac40a1811a040200fc01f003a005c11680a083bf077c3cc43d583222fac17943d39d122ed474543d19662237c16343cd966205445f082c686cf15b40bf837e829f0d9c599414986ae05240a78238812f025c07943c98baa157c5d583c2855733141554223807a088c0f340a183920282116c2b504590a666e782991b5236ca06cc6d901b1091612285b116650ba605482e880830a8402080f2876f0edc79a43bf835a0efa1e3c5d50ab10f0e2ea8560824f04945bb8126848b091459943c180a208221dfc5b7077d091616b803f0489000e001847b01e50efe02181dc840300fc07f408f811e025c10043bd82ca0eee16c827c81cf0b8413e40e19662237c191408982f206b417840278772009c04480f281b7036c07380e0877304cc051812a872703e402e80fa847b35b46b78235047a03ca1c8c4dd049f02b422d41df8f36093a03ac1dd00ea077a17dc7c10ab904de09b813916890bae04d80f2855704ec0d042a9966e024c175863f176e0bea0ddc10f01e9062e59c81ed1766062a0bac17503750a061c8828082870d840a141a386c2068a0d5c361035506661b082aa83030e440c0414b8722052a022c04507220662066c391019909ae1c8804504d509be1c8804504dd09de022839104ed09c6022839104e23762102c391008a08120dbc391008a06da0d0c391008a0682083c391008a041a141c00b0505044e1548112837f0aa40df430d87260c320dcc17503710ede1c98f28876b1d7c3b080f085df19842e884db05de1a1c00443b38ebe1d8409143b1830a0bc21d7c0ef02b60cf422d41c39662070c47280f10ec60542017c1dd005e078a144c28916610eb60798239063a14fa1d5c9ab135a03c21d4c0cb02550cd602182d9066907e674481f91d150e9e25b803901f10e966df82cf1b810e8e23a847d16890e861af836501dd0bae59b80930c7e0baa1cfcb3b107e2bec164418b967212cc0c5439b99de1e7c6764399966220fc59888e111510e5e0498095045d03fe07d8b6701fd0e560b883948457010c260822a872b010c2df81e683db2ce425981ec83eb2ce41b184b7037b07d40f7400b872206f400582271ab1002e0c0800a87273c841a28f228723343c0b98d1085530aa459a8f71152505d60ba8b32871f0af46a3438d867e0e2e2e98558871300dc2d9817103b90bf619b846b05f904ee677813b19d900ce01b8032870f2cec57d82c080972bec3338464806b00d40258032813f08e40f44083813e020a0e0c4d1052105ee2ac8561066e01e407941578f820582098c3d301e5041e098810702f501160e0804502ad0e1674983839cce39f2113cd6d044e35ba1c0cedb09023b721bfc55d175215821becd951b390dee0b8827c86eb36fc44c8dc084533b6c1148edc86e705c42a1436d867a15621b5c37106d603ba050c0a101890da66b688151add0d8671183251c490d5e2b4835686bb072407d43599da63b9a041c08305d10d5e2b38b4486ab36746d94353918a22d21a8c0cf01a203ba1a7cb330b6e010c172434d84960924193434b8b6e05c41a581af03b90d2e2db8171062e07741a4c1ad01dd0d1e27a84f301dd0d1651c850b16750d0e067833a80c3101c067806086832a4c52e42d785aa2e8c16b42b189f20ac2115c2d904550cee16c808701f10cd62df81710663076c5c981dc865b024c17d432b96660c842df82e480c302ac043806086532cec56e8a2903390c9e1bb837901dd0c961928b3286472cc445e82c6863f1f94163431b9cc639e20c4ce631cfd050e0c48142863337146ec426b84d636ba18acd991b5d) (q (ReplayFast.packedGroup 6 0xadc15983e107d203ca226c13308990df66ce8db906f907c606981f0882b03cc116841487cb2cd419f84d1083a02a41b5405d87ca017422a4493867a140c15c44918cca01840b283ae891b2ce41ff80cb096e1232247c68904bd10460308165064d0a2e030828a836f04cc0db43bb810e0eea1b9ccd9027609da147c4ef04720dca145c2b108210496147828b02490b2641f82c887130b641c44215868e0852246cb3909aa0bda00dc0170032006c0aa42df82de15b429f41198b5e1a0c16f8118877705c41dd41f7896e0d441f8419d83ee0672244c2d907c90cce1e28332860f081c183433386660b4a073c2e101cd121e3ae8cc482bb09040ae40c5811a0312208c0ef048605721f6c8c507690fae59d883f07d50ed61da82f282732cec41a83ec81cf1044073410d918a1d740864111827204421e1c17d0785120614f8485057911de15a816f044911a61798be3058d117e6e4819a88b30d1452e42f58eba0bd222ac043096e03ea1cec4ad09920bda16ecac114b909ae59d84f10cae074a0a1c14304d60a9418c42c386ea0e942274231858608c416e40bf9d1202fc1ce805488a712dc1f8418b89aa062a0cac4d501960bda08cc63d0231045608a8194889b028c09642e986ee0ba419342f1835a0bc20b2c1ad02c90d3e5998363069d0da64088813168d077e0838272838b3a5c20d40059ada35bc1b4823d19b2071400286f7143a1cfc3ae88e503bd0f9602184b701f109be76a8ee6828736541378319089a050a1efc82908d10ace15983e507bd113e2408d6c85371bac3fe41ab853606aa003c0070355066614d8198833f001c0cc4115822a067a182c453060910a62298ec08837114c75f418183021162066c0cd08b1066e6f1819a878335e422a42bb89660aea078c0f116610a261448b30835306a459c43a988522cc217ac2f5166107be17088d2818f07bc59c4081818e0202044c221083501ee282808880cb019403d4137826e0ea2138c135078106a62028486834f06a40d380ee828709c40a141ef86b612dc2188bbd03dd10a646f882902a10f7e1ef822c86f718cc1bd420f841e0c42200c40108a9103674a845e86730cf40774247848e0b1a155c34509e20f8a098c8eb081903d6032845c81e303c419c40ab89aa0aaa031ce891d1604c407a40158cca2cd41b380ad09aa199459a833f002a02ac06a805706e2018c104440d8f7e10321e3c4d508ed0876037837e812f010c04b411d9676195c08e414d829a05220d1cde1033504a6599832d166212242278b39091a123c52e8b3b068a04a41d983c6825305c4094821d08520b6406581a2891f12341968482891b2ce4244814f0915113e244832d089e123424142f5905222fc17a448d8912053c59c848b9666010c17244898b7e2cca243c4d505f112166bb8454890729846008a5c8157056c05543fb967628a41fd444f89e2113a240c1c51add11fe749845e88f7023413d43df87be0aca15dc0930575092e124824b01dd11e659c84050383070459c414f829e2ce223bc0a908b511d641f83cc85d303541744471841e367a18ac20f062906ee76d8edd070228140dd446f9d26117c75d406383ae018c22e446d886e11ae598846991be0f320c6cddd031911961078d9f1b650bae232805505d5119e31e8b44870b0e1422f42058c6605c42df82050a79118e2df844e837b06f459c43a385be0e8a230cb39019607d2214c0cb096e10d42b68428888b1bbc3fe41b7814606da093c0ad024d0a2607888e505122fa40c84443854e397208cc4bb02310b9659984b705c90f8e59d8ae107c504fe051813f08ea03121c2ce75166a2ccc72f82a7070910ae1c080f308273b6c23d8edc80073b6c76e8381000608a20b2c16508250b2e6df82cb1b810bc60b282f0823b101408e441582fe0b7213fc171082903d64c480f4840709fc10144158c862b7429e4101888610ac0804305882a0c12103c415040d0116215804484d710ac221826a84df10ac221826e84ef10ac13b42718856110c13841078856041a107c443041d0a0e22182828017110c0058d911b4d0456222811484071114101445f882a3aa222cc4431b1d11562218d8c88a71054755445182ce0bc2227c1710c6614f21a7cb33096e0d3a226c07f1b51112e56e8093166d0ae633282b883bb1bdc54987fc81372cec56f83e2812f16fc0ee407b813601ec079406380c600ec04b4449838e0b5a171cb330b7e0b8a223c657107e2cea1e9ce7307a639d2222cf970cce3e6214ccdb905310b3e3e0866706fd0b2e16782cb01e5099659c814f01a607c426882651669110e6c18d85086f2cc442044358a8a2e2c2a04433806203ca218cb39096e10b2217c3b71e850d260d7834886330c640a142f796720be45d982f68553130415441ef9672136406581ee885b2ce426c82ab81960be20aec16902b9068621581a1055510ae65780d319610e6e1fa8e8086e716cc1b940ab81de02ac22d41a18342041c1cd8cd8839706bc0d681ca885310ac09a8429039110ae07f803f04720e44079442984720e42154cb3706420aa21c8c31d02522e2c2a241bb88f627fc0dd424f8cca093a1aec33f0cca0e42131ce8904c63a2a0e7c0ad039d0bf60c68dc91bb9073e22d8bb708b906c60e782fd08c2028c079418d836206320a1c1b10285066e0d8819a8537) (ReplayFast.packedGroup 6 0x822016c5bf16650096012802d04110bce0778349071109e611c827885e3097c0138ad08547239466c407f80fe0bf2093c4d5024d03261518ec71d9d0126064804885d3175404f4251966a174c12842dd810236541be405b80be016a0c4ce6903110b6e2ea842485af2ce41a881f480c7018c59982a71669098e1318b3285a704ac24d8d46807f12dc01f41cf867e199426e81ce849335641244233838a08cc159c3d31cf909c626c827082c7015c0b1407b96660f1403d40d781ae0c32122c24505662cca15fc63908cd09e6277843484eb0d6c599412b825612141e0841704e503e613a827901f10ac610d8076853f20a4070403f807e0b5a14bc319047a0c52141c20f05fa063403f82588503089c242427d966a0d6c19942658c7e09f202dc05b0ff1094619f84dd166a0afc12880ee84b336a418a42558a862e8c29f424981aa358c1e0849b1a8e077a120c15908e2351c15e40838506020a022c0d5008908ce74c841a841b3a6421441e99d320c120dbce97085106b61fb82fe83430fdc741419f87ea0bfa0cdcdcb033506366e5818c830306046d041938302368a005c181001503360668da0832303346d14173819a002a080c101062105660808d9e8257068414f410783420a0207ec2410761026e04d8b3a81f7004425440f7890e336206fc04f1cbd020e1428499000d013e0278dd5033d013e0418d47029603340278401020e33640d08cc511d6002c1428da105ea3652041c083019a0a0408381a119b23314598875d11ca23140c840838016020c6d082851baa067a06ac107050102a6514819281072cc46ca882901c102066d482a5088d01ee18e8258809f002c6d18284809b2cdc1fc814c804f2ce41ff84d501020f841488b39009a013c04083e11662269c55e8ac1158a2ff41ff819511be009c59c834d0101009e041802716720de41bb84d5015e02a443b81ad0f820ac2013c42301961354095802701be01ea041c0cb09aa1974056812b004e037c03dc07b05d102065988081134e2ce426a8abd15822b145fe89ad07fe108c2138141029e042c0418b33067a035425b82f88107135420c845b015e237c106408196720ffc5988b33166a1292027cac5023e05440698b3915822ccc25b81a9025d013602689ab158a03c2026c04d16622b140a888e0809b2cc40408be302b2095c4d3865701ee183c10b8b31158202041f0826704422ce434086850c262b143ae812317c6034c085804f07fe05cc2b6814701fa03ec01e803701e6020c19c804c82e70fa4198817305b61f040f4832d05ba053c206415987b61efa07bc3ff01022b0407b412385c20b4a07bc26501a60d040fa8b3281030ffc5628b3116662cd44708b390942128a027c04f1672032c0858b33096e06a404083a0809f0eac07b8ac1158a2ce41ff8b3109aa048c59c89ab158a03c406581b702b22ce426a8ac107fe0f8402787e514be095424f404f87c21804303860f158a2b0417982c701b6047c14b8a5f1666171410d8217009e01da0acc1591665048e1e888df0fb21f940a8808101b6030c52f880307c208cc09183270f82092c17841cb91be11d20d6cb39035a072c19341ff84920ef2009c60f0c2a07fa006c013001a092c1dd445388a62ce2024c0f303920124104440d9666010c18f82e702da0cc20e6c40503990c6e23f840d07a60c6a0a6cb3709820532255cb3b0c6609aa254c013062e0812253c17f0ada15721ebc40f17ca0f5a252c83f11be1284251c4b707e112860698150836f135406581b6893f053c17c44979db627ec76e44439cea2cd417f830308860fd20e9c35b166502160428d47118a2cc20a2cb3509a20512042c0851672127c59d8633080a195c278849703a5127e59888e508e9040e0998102893b2ccc02185b7096e0d8c150449b9ab20af424a449986fa068a180c5c70ba22d1217fc2ff06020f4c7404273834209ca20cc4050831125e0d0846d19890c9e59c8327052112566b18484876b18fc23b42e781f60a841da41dd8662076c11a81dc832b065459c413785ce04da240c7fd10da1ffa223cdb71b990bae01582ea87b72a4c1ed433389a20cca166c83f0599108e2238422865705c404b431396661304021832a80030c4c00041298252158a1d8c169076111460bf8560875f19941d742a985522cda0e6c657039910ce277859b02bd01e603c8432876b0e4c15682d683e30ed4598412386ee100c0f840c182462cea027c1c9009e0302158c0ef0562114210fc21f02da079a20ecb3509ba0cfc20e409f89de027a0a9c0cb01fd047659d85010d120472004c68709a600220a4c14902a50b7e2108ba305bd04863198121167506060c08d6d019a052c6a38b951add11a61108a8483ef07dc59c43ed87da2cc2216c42d16710cce1998b34873b0e7459c410d821a2cc21efc3df1661057627d815c87ab0f5459842d388d22cc2042c481080101ae010801d0479008e042802300d500ae169802b05a1026e514809a85930b2459d419d833a2cea0afc5631722157a0a6cb370642057a0a4c36f1669051e0a4814d028e08e223ac47516610bd617a8b30885b12cc21643e980862cca1d3c351074e03ba0a9cb3509a2054a039c0730ab10f863448b3887170cfc1c5407781e60c7403b4323966220d419143c3807e04d407d42b581e608e41e142b3856a)))) (q (q (ReplayFast.packedGroup 6 0x12dc04a8b331cbe013c59c84b71dde072c662810700ba36540668b3117da237c16382e102a2034c6ea808115f63b1c556812f04ce0884021848908aa08ac18f848b07260a8416a844b1d62351c01d8f2d02560b2c0798171066a048c1be81db034608d40cf809b02c1025604a83ff156e04bc05540959666397c59c8eef039601746ca8b3117da237c163815101a637540408afb1d8e2be4162834506c228a40278cc5020e033466c813b008a0df40d1819f05c2028425b824d04720aa47968a930b7e122422a822b05620e4421a809503923ac41368325021e06941178d5901da0dcc10e8101031102f6662810d19b1026e43a8da90285020659c8b33155e2ae418d8081029e0bb2040c081166a2ae41a08b3901962ccc1f081f4801b18cc0064081955e2ae459c831b0196114c599407585b2010c1a5405d80ea2cc405e8b3301022cec41a83ff1672237c0e5829f01960b1c17080430b7e0c1402e8b3702720aac333816c81032ce420280bc80eb2cc40b380bd16760ffc04d8f2d166603842df883500ea037c72f8d591baa2ce425b80cb01022cc40b380bd16760ffc41a807501c22cd45498b33096e032c1f78665166e0f8c0e88139055628d414488df10ea091c3fc8161026a04cc02f8239024e04a414e828d03b902066d482a511be072c14f83a9048e33146a381350266064c11c80810346067c1058b3b04060ccc0cb420b9d8e0fbc59b8eb107c60d84777814283bb084c0e44167817a101459c40759662237c4148b33017a01d405e8405167101d659d832303960b1c1708b39096e2ccc2db8043093a032c0238074817b2ccc598882911be02f4250845280c706e41058062817b059c5998b3906c612dc59a8b311526053c46f8829019607741ef82c708b20b8402183930179077659c816716660d8c0a78b350671059e1768b3282472ccc02184b70196048c0b340798086032c25b82d908c618cc081815303b60c7403c8542837f0c1c0df4167966616fc173816703b9018e1c18ec700c507161ff83f081f30c1c0e280f880bb2ccc02e8b33096e010c1ad8448846705c40ed421d845208fc22241a18ada1142094c31d066e04a20b6c16d0ada08740ed4143827633646ac823305fa0684103817502860a120c4c307034203e60ba8359053102f61e180f90561018e03180bd03110a660dc82859e7a07ec089426f90160a6a0c4cec71d622cdc1ac828506be06ea031ceb103420e0c7588b3706b20a140318228828706e41ac82850702104c767823d028606220acc2d31ab209dc0ac42598602057a119ccd9049235641b9815982b20e3c2324111879e044208fc44d023e0ee2064c26f01920c2a005c1930015089e0c0800a8327089c0c9418d8502064a0a2c16f003a006411c814480ff08cc03f82590319000e0dc8359050a000c18441bf86b205d40dc81128313062417f41158532107c0f44113885e0c3c08981bf0229038e54980e28613062417f8ece850f365408041679666059c2978310828b006400e8144844f041c11382d28503092406a8280837f3d440df41139eb2044a0f4c1e9050d081e1038286853307a4184424188e20a62080c24102010d761ae8b3085cb0b945994241808a0902174c1a301060ca2022c04505a505f600e801902fa0ba2105cec704160d620acc1591b650dc6105826e86db16fc1c840098bb600220a2c021101e105202ccb350bc601641b8814484f316c413c436985fa0c321afcecf002e11ba1aec8c507a90c566e082fc836f20fc46f83cc8337365408380cd05a60df46d48d9d1b6635646a38273033639d41cd80bb1cce0e140db40318062076a14bc4f508150a0e1ff89a706b9047e08f805a800736541c0841300060a5a05dcd9505a636746ac8d4704e60a0a001c0bb07fa000a161c26901dd083e54983d68337117c1d2845f03360dd4227831482030a0c161820f071e040206cc6f501b10b0e03f82839b5236cc17e82c305050b4e08382d286630cc40774203870e2cea08ac203022906fe7ac81be856316fc1584271819609c2199c34509e20e7a113c2270929018e767806308dd011611380448653397c0cf43179ac60f02187c3b7061d0c2e76a8ee8850f3b4c18542859da63ba20b9c173050d09560b982848017002c14241139f06044a101cf83040501b62b6825500da0dfa004c66300110bb61998b3881b31d8406c429f853e2cc20e5c1cb166104060ac810081fb13d407e415982560562022c04509090b6e1948b3680130bb400442b389de199419b856b05b508366628372836f06dc159820c84c3098424b831686732a4c2414333896e02aa18bc369047d0b961af82e4862718cc189807681c32ccc59c80e1096e2cec20280ab06ca092e59d840504d2092c25542e5808616fc18b82e4865310142048328815702ac59c41a99672032c0d44331868e0db218dc40508120b12070cb33106a0cd407043198c660b7a189c633084106c61f784d503610c4602184b7062e05b41a882e68177370444a8dbe80c702ec05e8062802f005c00c8262861b397c0d043059666010c260832106262eb4171420f841e01fa17fc31b1d750a066b18280807f2ccc1ad83cb007d0bd623f820c8343399c0d0423388e2083a0d0c1a1046500a61a285a114b9009601280cb16710096012802903b600b2014c0290062) (ReplayFast.packedGroup 6 0x802015c3c305be00aa027c0b5016604da022c17104c900ce0d780d1006500d606880348083336409d804480530af40b88b3300860cac25b8b330b7e01ac6b6823d00820c740a782e3175a022c59a8a930051012e59984b701de0e8401c82a0805716c403b401b9676002c1644015802a2cea00cc37d05d1005600582cc801f2ce4007842d04e9003e1f78b3880172ce400c8b350036002c2188b328017199c57d8019166a0cfc080800b17da00ac00a800f063601bc3218b33068e01b200ac019166a2bec2018667067e0404077801b083a0944129832d07de3ac459b801511d6002c73a80811d8e3cf457c8bed00b20c6c5328f2d15c22b645998e5f03f60a9c02783031baa037c23582c70f1e331477787f9090221d413087d7033606fa015cafb0806006400d8667166a0cfc080800b0096003c57d83ef166e00643338b35067e0404268800b0636190c56e8ae1068e05a4599803f075a0b64015404b81de094c0448b3300f612dc01c81c90396054a015c05308f5006e00c8b3503a5005600c8b35002a0d6c5994015802a032c00c8b3509a20cfc00d8057089a075c0e38b328037199c57d8019166a0cfc080834715f6006400a8b350cce00ac2e585df0096190c59a833f0202032c2688b3300ba006c0d88b3715ba09a40778169075a0ee402980a3011a117403e83a304f500ae00a80cb00322cd457d84d100160cfc33382d1022e00ac2b18559036202641758b3701da03cc0ad811b00ce01a422e80510635012e57d8019002a2cd4268800b067e199c18d804b00aa0224599808f02a901463218ae104b900563338afb00322cd419f8101002a174c1c5836f04a60f9a00ac0511dde0052028c0cb00322cd457d84d100160cfc12781cf0636100c59b864315c211dc121829502c5005600a81cb1989005666c80d51b5204ec022819105ba375466c80d5006200640d181ab0886199c57d8019166a0cfc080856d00a204ec66c80cb1ab20dcc02e82870029016600c8b3517da01bc06584531665014659a833f00b2085200ac0191cea2cd40408afb1666397c15384b700760aa40e283fa80172bec00c8b35067e02047638f3d17da199c1a280e1145228dc51a8f2d03f62cc46ea8b3909a23bbc07f8d590386037c23588df19b2034c662813b050209dc0c6800b02020054087806b094e15b41208da906fe0b3c10c81a302b201c40bc88010ff206ac2218dbf06d6037417e81ed166e3ac411480f4802b199c5f68afb00320d140708a37146a28a459c80ff1ab211ac662800b038633640c6813b04ee0a0459888df058e037c0698eef166a13446ea8f2d01360cfc73a80810392019404d80e1146e2fb451a866715f600641a28a29167203fc0e181c9166a0cfc0808d5908d633140058cd9031a04ec13b82811662237c16380df01a63bbc2688dd503f63cb455b8e7501023b1c79e87c1002a06146d482dd02b2068c0d58443015e0fbc7588073025a0144079842b00a6035a00ac1c31dde2cd4268833f1d8e00540bb818f0d1a0dac0f680ed166e3ac404f82f9038212ec04e868a80cb15641bf83f300ca21d402d820880cb36a416e80bf07de3ac40e48d59001633640c6828102762cd426881fb067e3b1c79e8da905ba05640d181ab088601cc22e812d00a210ac03280d6817f05640d18453017e06ac2218e5d015e00ec433831481af06fc6df836880e70fbc7588e75014610ec13181551db6397403940af9dde0cfc22d805508a602bc1318e5d03e600ec4288286813f072459a84d11cea056c02b80d7089a10ec131825b1db6397404f4101880e0f1a07fcb3509a20cfc08280590306056c1f2845a81eb0c340df405380a603d2076cb3509ba04f41dc80f281c3006459a83450cce0e343e0838b01362fb451b8a3514ae03c426e80e101a6047c59c80f300a20522070cbed01bd026e00c8b350cce026c59980e10ba609f459c40e1868a28a42b583910432088453040df9662237c0a8409f87f63cb46d48d5919b20354124818d00620b740cc830301f20e6c6ea81a28137053c04d834500322cd419f866716660f1459c84d104fa0784196805f0ad60bec3fc88df1661026e1a28667042d025e777830d037d01ce1cd80f880773cb41cd8ec7007501be1f782da80c70ecc1a9404789de05f410b803501e500ee1c182f503d205d4031828480070c34103817500060a1201ac379036600d2018c17304aa0a946ca80cc803300ec59c80191766038200ccb3900762cc446f8bed00322ccc25b803101a60b642db849d00860b541e6845507260ab2018cb3111be2fb40a840218196040a00ec2d9007a00c407f401996722cc446f8bed16660074599803b091a006404083fa803b2cdc1e680cb0455006600e8019167200ec33384ef04720084039855d02f201bc59982e5096e0e541a880de8043011c5998b310042007400c803b11be2fb43338097008600ec00c801d051e18e411c8b39023205ac16c855701da08c4180409781361f641e84047867a00ec00c801d09de05ac16c8667008e01bc0bd8b33012e0efc2c982d6808f00ec0b585b305b22ce40f18047013d03b659c84b71662237c0f282ae81c300ec2308b32817b0b4c05e824881bf164c2cb81bc8157028413c409f967216942d184d50521026e277809f056a055a04ac043067601d201dcb391666)) (q (ReplayFast.packedGroup 6 0x1b47968383003a005c1588643013d003e59c82d9004200a2004c03f00062ce45988009006a05942d9817105b22a4c0308001001e2ce4172400f869203bc019803700be079c40787fd11bd00060018b3908221994065806102ca13bc2d9817105b204641798001067a100c253839d01e600f4017800f0b4610cc11b832709a60d5a01ac133167200d421e843f01960bdc12b403580060adc05280c480132ce4001811902ba13bc0c385d500c2002415986650196124c15c83c9066200d42208457028e011c11680c4800b2cc4002803e804f017401540058096001200fc05d00562cda009c00316722cc400988e50cca01841b184b709de16c403a810d019607d42ca85a3034203f4013803905b20b9a009c4610b1616542d1859d1672000c2308683015a135402782ef096e0654332806106c603f412281a10026023400f813f08fa10e41ab807a8087365402e402d805a39ca01fcb35005b2cc40018665067e008401f823900862ce45998269005a07dc1ff803080870a5c001403f967200fa020c0030c7e024c0b783b501ce10dc0f5400180022ce2018c07300a500b646f8003004201f4038805d005a0d1400d402d82e22ce400184d9015a013c332833f04e208e4065821902be0dfc1b385df0b961f04079805b005a049c09282bf05260892016cb3909b212b4239811080570114001402780060184161401d80fa0bd404d846f02ea01340dc80a2802b02e405b8027028100360fc82290151000e037800d00063564047400f85b216cc11940039672003c59b800301960222007cb31010e002c02b8b39019600340018b3305b212dc12680950155000e0058b31010e000c04e8643002a01f404c8b3901960d140b882d9005a019c10d85430122072422a8b3280072cc40438015001a023c46f82c700ba014c005807d003a016406d80c3005601f40368ec707fe37540068d4702963314095819105ba068c6d48031035601745988015011e02ec0d68b3901963cb41398eef08a639740018eb1001d00ae59a8a9303fa1ff407580e901ca07bc46a81b508d100360598b37166200340208b331672032c043800b096e1234230848f00f20b6403483450c8600aa020c0b3166e2cc4043800b00ad00365998b31010e002c0598b370132375402a8cd901aa01040c882dd03460d1414f8d95010636a41aa801503f63cf47968eb11672032c25b8051021e0ff416f82fd0c8604840d6809d1d8e071404b8b350452083c0068042812f003404b4051966200540108b39096e032c043800b01662cdc00e8099004e0fb40288239068a0db407940b396622ce40658087001612cc03e8015003a02641a2802707da18fc599832100a20b7c15d40419662021c0208cc5118a0f4202acb3100a9007600e8098806b2ce401a828a816300340214055801a015200ac00d00290076006801c804f00340134057801a015a039c00d00e5014e0068052801700340054063801a018a057c00d037d02a600680f88077003401d4003801a000a053c00d0311028e006811280e30034038406f801a01ba00dc00d00350286006819c813f00341f54067801a019a02cc00d00b1027600682c08133003412f4049801a0122043c00d03a901b600683d880470034011406b801a0f72034c2c1001b003459c4065881e237a026c0c906e22cda006c04d01a20034599404d809a2ccc1ad8098809b01b459a8068800b351c0a58d5905a6125412480051989012e6ac8281054602f2021c04b00860134047835c8087023c02181d900c9010e0108b3900862ce404380cf09122cca032c04b003a023c59c8021166600b425b804302120d0c060823b01b1012e03e806b0016097a021cb3300860b940b882d9034e087c111823901e60e4427a804a80ab01f40ea800b00aa019412f40219666010c16c8b39096e008200ac07d00460f7400a409b85ea045204ccb3908f22ef4229408f866a2cca045c16509220044179408983162ce2040c27301ee077a03ecb3700fa0fbc59c407d829a2cca03dc11909de0962027c0b1014e013a03cc689036e2cea019c379006501d65998075069d01a6034814f166612dc0d44069867218cc5498a610442116459984b706321014006806901a20d9401c846d05b20b9a039c00b00e501de6ac8277050d01ce03282c880af015c59d405380a62cea005c00b1675018e0318b3a80e30a0c59d400d801a092a037c1cb167501b6006811c80d720fc59d4069801a09aa033c27f167501961b08b3a80b30eac59d405587322cea026c3b3167501261088b3a804f28d459d402394522cea00eca371675004e20184d502b6012c024400d96662cc441f805d003a13c402a8013010e02340068b390c660b6425b80c7166a02a418c8023146a28dc1f683c3075a05a41d081a880472ce425b812f035100760658b3880272ce402682d900ca03ec0058056801b0b6459c805900ce01642df8171001a0b641958b39004e004c1b283a1025e008c102810b156628d4192839700f21e040f8401380b216fc0b88b39096e02340e580cb00260074189406781f60196006863306f607fc23683a680b32ce40268a2915ba0162013c027009a2ce202ccb31001620fc178405795ba28a417840558c660f8459c8405039a0d3426a829080a72cc441f88df02a100ae050802a8003100c0004051826a) (q (ReplayFast.packedGroup 4 0xfa001c0010005001e49a803e8007000c0508b308003008c000400580262cca001c00100d6007a000c03f166202c40218003167235640c0800500c23cf40fd80071a8e00240008cd909aa02b412481df1baa00640058b39003e00fc59880030002001c0b882d909aa00945498413037610ac11686ef02fe084c46f87fc8017022c02e8eef00563ac40028ec71e5a02bc02e804300563ac4186800f00fd000600580031672001c002806102ca000417980a5002213541d7400b966200fc5498015010e04c40784009800e351c6ea80090345001e59880431ab206040038dd500961262003cdd51662000c00f803f005a3bbc02e80431ab2089c54980051d8e3cb400383291666004c72f839b0016038c37b88e5065e09bc0a2800d00563ac2005c043005a007c5988eef007e017454980051666004c72f80211ab2089c00383291d8e3cb4032801700ba2cc400f8cd9027601dc662800b010e018c04c40178076005c13181bb11be029c0208eb08013010c5988d59029603341be82d305020c5c6628cd90102021402440059666007c598806d0036007c01f80431662003c01080b1000a35646ea806d00de002403f80310419002600f8043007e00b47778b31001202c41a28dd51ab20604010800506fa068c72f839b003207ec79e80271d62) (ReplayFast.packedGroup 0 0x40028b33029e001c00183ff05d900160028015007d000600280010682)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040010000080840000000000000000a00080000004202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040010000080840000000000000000a00080000004202000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040010000080840000000000000000a00080000004202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 58, 87, 101, 103, 170, 175, 183, 204, 218, 230, 235, 250] 0x4000840040010000080840000000000000000a00080000004202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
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
    exact (j6.mp hpred)
