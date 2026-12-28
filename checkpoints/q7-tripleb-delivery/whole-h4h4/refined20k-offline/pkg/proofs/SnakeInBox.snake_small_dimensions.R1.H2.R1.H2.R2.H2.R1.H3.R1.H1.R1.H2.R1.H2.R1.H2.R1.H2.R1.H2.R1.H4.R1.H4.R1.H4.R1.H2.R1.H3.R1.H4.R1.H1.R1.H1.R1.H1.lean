import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x116a2b)) (.fork (leaf 0xe619c31843) (leaf 0x1428d4))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x121812)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15222414809)) (.fork (leaf 0xee1cc33857) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x103e00260)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3ac5786f)) (.fork (leaf 0xe21b435865) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe7dc838e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc5b8b3)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11ee36270)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xdc5b124a)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbe15c27847)) (leaf 0x2022043f87d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x134838)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf75e725a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbd5732e4)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13e84c)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 31 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 64 [63, 62, 128] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd45a1246)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xee19c1b827)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x109e0c264)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xe21bc2782f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12b826)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb4561234)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13b8c6)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x149862))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe2dbe24e)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f44087d)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11562326a)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x5b036)) (.fork (leaf 0xea1cc2a835) (leaf 0x15587a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xfedf625e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xc4d82302)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1386694d0)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 2 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ca1d432863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x122894)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbe15c0f817)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x106e06262)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xfa1b43282d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12a824)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3cc738e3)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12363f272)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21a433849) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdf5b736c)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1cc2a853)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x111e1c268)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x153876))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfb5ef3dc)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc157b2f4)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13f84e)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 27 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea394628a5)) (.fork (leaf 0xee1a433827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x7e0ec1b833)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x10ce12266)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1de1bc3384f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12c8a8)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb8569236)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12ce52278)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d61bc3584b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1288a0)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x17e2dc578a7)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1378be)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea1d432855) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1308b0)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc8589310)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13be70280)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1b432863) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xce595242)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xbe13c0f80f)) (.fork (leaf 0xfe1dc33857) (leaf 0x2bf))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x105603262)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe3bc678af)) (.fork (leaf 0xda1ac3282d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe9dcc252)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1398c2)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21a433865) (leaf 0x14785e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xdd5b324a)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe16c2784b)) (leaf 0x2022043e879)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x110e1a268)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e61cc31833) (leaf 0x152874))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf95eb25a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xbf57723a)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13466127c)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 64 [62, 60, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 27 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 4 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e63ac71863)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd65a5348)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1622b41882d)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x10ae0e41a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf15db256)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb6565234)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12a64d276)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d61ec3686b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe3dc037e)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de33c5788f)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x117e2826c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1d432855) (leaf 0x185703604))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xffdf825e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc6d8623e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13ae6e280)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 29 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ca1b434865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xd259d338)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xda19416825)) (leaf 0x1021e434839)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1328b4)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e638c69873)) (.fork (leaf 0xe21bc3584f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xeddd4254)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xb255d2b8)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x125e44274)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xe21a432849) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe0dba24c)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xea1cc32863)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11462126a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x154878))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xfcdf225c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc357f23c)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1376674cc)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,(up h 60 [64, 52, 28] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 38 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12581a)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20230440841)) (leaf 0x1021fc3b83f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10de14266)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf55e3258)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xba56d236)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12fe5827a)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d61ac3182b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe6dc6250)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3ac578ab)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11c63126e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0xf21dc33837) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x102dfe260)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xca58d240)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13de74282)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 63 [64, 59, 31] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 30 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1c61cc33863) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xcd593242)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x2bb))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x131832)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1b435865) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1298a2)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c678c7)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11fe38270)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdcdb224a)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xee19c2b847)) (leaf 0x2022043f861)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x110619268)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e61ec39863) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf85e925a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11d80a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x133e6027c)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 31 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 64 [63, 48, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 27 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd55a3246)) (leaf 0x1161a7))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0ec1782b)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x10a60d264)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xde1ac3384f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf05d9256)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb5563234)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12964b276)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d61b435863) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe35bf24e)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3345688d)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13683c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6a054)) (.fork (leaf 0xf21d432835) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xff5f725e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x11f88e)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1408d0)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639471863)) (.fork (leaf 0xea1b434865) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd159b244)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee15c1b817)) (leaf 0x1021e43b859)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x107607262)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xecdd2254)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xb155b2b4)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13a8c4)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21a433849) (leaf 0x148860))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe05b924c)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x20238440861)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xea15429815) (leaf 0x1358ba)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xfbdf03de)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11e88c)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x136e6627e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,(up h 60 [59, 64, 44] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde19c31827) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd95ab248)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1722dc1c837)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10d613266)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x108a0f) (leaf 0x150870))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf45e1258)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12de54278)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d61ec35863) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe65c5250)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee39c5b8a7)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x11b62f26e)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x11620c05803)) (.fork (leaf 0xf21dc39867) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1025fd260)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x120890)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x141852)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 30 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ca1b432863) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xcf597242)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xea1541a815)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x105e04406)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023c4778ed)) (.fork (leaf 0xe21b43282d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xca12422843) (leaf 0xeadce252)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc728e3)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12263d272)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xd219c32829) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdedb624c)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c2884f)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11161b268)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfadee25c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xc05792f0)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x134e6227c)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x124898)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x720dc1a833)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1338b6)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf25dd256)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11b806)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13c8c8)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d61b43582b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe45c1380)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee35c5b897)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x118e2a26c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1d42a835) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1005f93f0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc758730c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13b66f280)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639c718c3)) (.fork (leaf 0xd219422825) (leaf 0x146685508))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x123816)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1941a825)) (leaf 0xfa1ec3986b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10960b264)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xe21bc3384f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee5d53a8)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb355f2bc)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x126e46274)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21a432849) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12789e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c440871)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xb215422815) (leaf 0x114e2226a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x4e01c)) (.fork (leaf 0xea1cc32855) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12f82e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc3d802fe)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x137e684ce)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,(up h 61 [62, 57, 53] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 38 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14685c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xdbdb024a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda19426845)) (leaf 0x1021fc2f83f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10e615266)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12d82a)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbc5712e0)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x130e5a27a)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe75c7250)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1388c0)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0xfe1dc39867) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1035ff260)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xcb58f240)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13ee76282)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(up h 63 [64, 47, 31] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 36 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 15 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023846f8dd)) (.fork (leaf 0xe619c31823) (leaf 0x14167b284))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x121892)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19222424809)) (.fork (leaf 0xee1cc33837) (leaf 0x2b9))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x103e003fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xe21b43582d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x129822)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c678c7)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f637270)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdc5b1360)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde19c27847)) (leaf 0x2022043f879)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1348b8)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e61dc39833) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf7de825a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xbdd742e6)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13365f27c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 64 [63, 60, 128] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xd4da2246)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x620bc1682b)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x109e0c416)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1bc35867) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12b8a6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb4d62234)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x128e4a276)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61b435863) (leaf 0x1498e2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe2dbe37a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc4087f)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x115623444)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0xf21d432855) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfedf63ea)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x11f80e)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x140850)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d6394718a3)) (.fork (leaf 0xca18c22825) (leaf 0x145683286))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd0d9a244)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13e25c0f817)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x106e0640a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xda1942682d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12a8a4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xb0d5a2b2)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a844)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21a433829) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdfdb824c)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee1cc2b853)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x111e1c436)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb613425843) (leaf 0xfbdf025c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11e80c)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13f8ce)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 24 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 0 2 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea39462865)) (.fork (leaf 0xee1bc33863) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd8daa248)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf61cc1d833)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x10ce12422)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf3de0258)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb8d6a236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d653278)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23bc758af)) (.fork (leaf 0xf61ac3184b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe5dc4250)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c578a7)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11ae2e26e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea1d432835) (leaf 0x15787e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x101dfc260)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x120810)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13be704de)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 30 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce394718c3)) (.fork (leaf 0xda19431845) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xced96242)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xba1540e815)) (.fork (leaf 0xfe1dc33837) (leaf 0x63e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x105e04262)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1b43582d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xea5cd252)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728e3)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121e3c272)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xd219c32849) (leaf 0x1478de))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x12689c)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde1ac2784b)) (leaf 0x2022043e841)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110e1a432)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1528f4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12e8ac)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbfd782ee)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1346614c0)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(finish h)⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 64 [62, 32, 128] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 27 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da39471865)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x124818)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1622bc1882f)) (leaf 0xfe1ec2d83b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x133836)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xde1ac2782f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf1ddc256)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb6d66234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13c848)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d61b43584b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe45c124e)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e2dc4f897)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11862926c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1d432835) (leaf 0x15687c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xffdf83ee)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc758723e)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13ae6e4da)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ca1d434865) (leaf 0x146685286))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd2d9e33a)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x15a29416825)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x108e0a264)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xe21bc3582f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee5d5254)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21a432829) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12781e)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xee1cc33863)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x114621440)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x87)) (.fork (leaf 0xfa1d439855) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfcdf23e2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc357f2fc)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x137e6827e)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 38 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce38c63867)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14d693524))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xdb5af24a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xba15426845)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x10de14426)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf61d439863) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf5de4258)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbbd702de)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13065927a)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10210418821) (leaf 0xe6dc638a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1722dc5a8b3)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x138840)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0xf21dc2b837) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x102dfe3fa)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xcad8e240)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13e675282)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639c728e3)) (.fork (leaf 0xe61ac31843) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xcdd94242)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xee1cc2b837) (leaf 0x2bd))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1318b2)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de39c678af)) (.fork (leaf 0xda1ac3284d) (leaf 0x14c868))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe95cb252)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6b8d3)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x139842)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xe21a433865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xdcdb2362)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xa213c2684b)) (leaf 0x2022043f841)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x110619430)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e61ec39853) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x11d88a)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x133e604be)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 64 [63, 32, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd5da4246)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf61ac1d82b)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10a60d418)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23d4798e5)) (.fork (leaf 0xde1ac3382f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf0dda256)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb5d64234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x129e4c276)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61b43584b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe35bf37c)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be33c4f88f)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11762726c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x79072)) (.fork (leaf 0xf21d42a835) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10c14b) (leaf 0xff5f73ec)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xc658523e)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a66d280)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 14 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 29 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1a432845) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd1d9c244)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14227c1081f)) (leaf 0x1021e43b839)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10760740c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3cc71873)) (.fork (leaf 0xe21bc35867) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xed5d3254)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xb1d5c2b6)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x125643274)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21a433829) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe05b9370)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd219c32863)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x113e2026a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x85)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xfc5f13e0)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc2d7e23c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13766727e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,(up h 60 [59, 64, 28] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 0 4 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 38 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1bc33827) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd9dac248)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x17e2ec1f83b)) (leaf 0x1021fc3b86f)) (.fork (.fork (leaf 0xae15429813) (leaf 0x10d613424)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1508f0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf4de2258)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13d8ca)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d61ac3184b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe65c5388)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1da3ac568ab)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11be3026e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12620c09803)) (.fork (leaf 0xf21dc33857) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1025fd3f8)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc9d8c240)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1418d2)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,(up h 63 [64, 59, 55] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 30 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea19431825) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x122814)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7e0dc0f817)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x106605262)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023c4778d1)) (.fork (leaf 0xe21b42682d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xeb5cf252)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1de3ac738e3)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x122e3e272)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1d21a433865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdf5b724c)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb215c2a853)) (leaf 0x20220430841)) (.fork (.fork (leaf 0xba15429845) (leaf 0x11161b434)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023f4768dd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfb5ef25c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc0d7a2f2)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x134e624c2)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14585a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd7da8248)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xea1cc1a833)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10c611266)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xde19c2782f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12c828)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb7d68236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12c651278)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x128820)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be36c4f89b)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13783e)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x640a813024043084)) (.fork (leaf 0xea1942a835) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x130830)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc7d8830e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ca1a432845) (leaf 0x144858))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x123896)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde19c17827)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x10960b414)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xe21bc3382f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xeedd63aa)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11a804)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13b846)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21a432829) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe25bd24e)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e440879)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x114e22442)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x4f01e)) (.fork (leaf 0xea1cc32835) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xfe5f525e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xc4581300)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13866927e)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 38 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce31c53867)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xdbdb035e)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xea1942a845)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xb615429813) (leaf 0x10e615428)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e61d439863) (leaf 0x151872))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12d8aa)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbcd722e2)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13165b27a)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de3ac678af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe75c738c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17e2ec5b8b3)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11e635270)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1322240c809)) (.fork (leaf 0xfe1dc39857) (leaf 0x2b5))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1035ff3fc)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xcbd9031e)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13f677282)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 36 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 31 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 40 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22dc45e88f28cdf1cfc3bf466d885224fc215466b8256129c0cd46698efe238a330c43f128a110232ec7a70fda1f7232dc8e10d46230c36246598f5e13aa317c8670c7221fc42a462d91c60c4c4a1830e86270c4c471462b8d46239a28dc53d0a35189635186248c530b4416584c08c4f10942168133089613e2312c8e1118a1b12311c5190d36182c30346218c3619ca302c5190c1618f43034603837609522ffc2551266093a2fec395072213e22fcc5f911e206cc0cf86748bf3068c0dc86748bef239c45488b50bcd17d63c089850f09179e45088e68bcb237404380c28bc71e443c5850a8bc30fa426c45df8fce1fbc47945db8c36181a2ecc67d12e619da282c5030a0a1b2a2e3c0e501ce13e22e2c78311c5170e19f833b0981170603e80be8b7f0d0c1a084c08b7b0c6418d84f88b7733ec685455f8abe2e422dcc55f171d16ce2af8b8c8b53157c5c545438a862aea2d3c543157116962a18ab68b47150c55a459f8a862aca2a4c549155916762a48aaa8b37152455445998a922a9a2cbc549154915362a68a8e8b2b153454645938a9a2a2a2c8c54d1511163e2a68a868abb157451a457b8aba28ca2bcc55d146115d62ae8a2e8a9f153c50b45558aaa281a2b8c5551409155e2ab89f88a97155c4fb454793d2151c2a589da8adf151c4eb412f91b204ba050c8d90141015646c80548adb237c04d83db01b115ae3d387ed0fad15a62e986fc8acf0d24260456591c612942b1c2b10615158606d88de8abf2e1c0008b888ab31b4c36a86d70db2142c3cd879f11e5154e46f80d9006a03722a8c07d00e5027e2dc809f11c115365418519150915265508aa3025b188409688e08a8b2a4448d8a9282b72af40ad8abe8a872abc29b8ab0801728e4005855b0aba29ac2a18a27146a29140058a6d149629522a1ca5d14b628744898a1e8017157c2b0855d146e156c51485591436155450685530a8a15242a685510a86002c6848d071339002e00589aa8a87150c4dc45518aa2270a2a6c54d13a115262a489e08a8b15144f845538aa627fa2b0ca391491157e5258a588a8f151c4e28515138d151e2a389c88abb28ac2908a2c8ab7153c2ac8a188a9f156c2ae854f0a96151c4f589ed13ca27644ed89d513920b4c4e3455d8aae27ea2adc555141115662ac85570aa627f22acc5551415155e4f9800313e9155650085171405154e2a2854f13dd15162a4854513bd15262a68549139d15362a8854d138115462a885531a0e34144cd4553801626a22a8c543136d153e2a2854b13b915162a48545139915262a68549137d15362a6854f1a0a340c4cc454f8016269a2a6c5431369152e2a28547139515162a48545137915262a4854b1a0634044cb454b801626922a4c5431365151e2a289bb0a8e152467f8cfd1325152600589a08a8f150c4d745458a8a151c6808cff1329151e00589a28a8b26c42a1c8d91359002e46a899e801300244b1800a8a8300244b0800a8a7b00244af800a8a7700244ae800a8a7300244aa800a800f002449c800a800b001448180068a6f001448080068a43001447f80068007001447e80068003000447d80028a33000447c80028a2f000447b80028a2b000447a80028a17236c46b88ee89f3236446a88ec89d7235c46d88ea8983235446c88e888bf233c0054459911e002a21bc88d00151046401800a881b1d4c00344058ea2001a1f7c74d000d0f2e3178006877b18ac00343bb8c52001a1bec627000d0dee302800286f3180c00143778b8e001a1bac5c5000d0dce2e1800686df1704003436d8b7e001a1afc5bd000d0cbe2dd80068653167400143278b36000a184c599000d0c162cb80068603165400342f98b26001a177c591000d0ba62c7800685ab15ac00142d38ad2000a163c0070ace0012162c0070aca0012161c0070ac60012160c0070ac2001215fc0070abe001215ec0070aba001215dc0030ab6000215cc0030ab2000215bc0030aae000215ac0030aaa0002151c0030aa6000214bc0030aa20002148c0090a9e002a143c0090a9a002a142c0090a96002a141c0090a92002a140c0090a8e002a13fc0090a8a002a13dc0090a86002a13cc0090a82002a13bc5390011099629b800884771464004420d8a2e0022105c515001107de163800483cf0b1400241e3858600120efc2bd000906f615d800483330ae40024197856e00120cac2b50009064e1438000828b0a140004143850600020a0c27f000104fe13d8008827b09e4004413b84ee002209cc145000904de0a18004826b05040024133827e0012081c13d0009040609d800481ff04e400240cf826e001205bc135000902d609980048167040c00040b181fe0002057c0b7000902b605a8004815702cc00240a981620012053c0af00090296056800480ef02ac002407181520012037c0a7000901ae052800480d301c4000406780de0002032c06b0009018e034800480c3019c002405f80ca001202ec0630009016e030800480b3017c002403b80ba001201ac05b000900ae02c8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1464082436186c223921b2c36511c90d9e1b388e486d70dac47243e58a720f921b4c36911c918c629b863092f3145c03940bd817a2372062c0c511b902fe05f88dc8183030446e402d8a2a00b2164c0050591181e29b8146896f14ec25b406d800601b213ec5190c0d084e10988e0842308444704007800e09f210ac21511c10c3618688e291a315044684315862a238a185c30b11c5228645088e692e7002446948a39136239a44fc8a311cd17ce44f88e68be3227447340d981b2237a267c4cf11cd17be2f788de8b43145c2d045ed8be6237a2f4c5e911bd17ae2f888de8b2717ac46f453f8bda237a22ac0090a7d1146228845511e115e647086d50d71155e2c9857914f229ec5388a6f149623740768a5b14c2293c51c85568af315e45258a4f1472155a4b4c1bb12c7098c12b47c3983e1f0c610496185b20b7c260495f8a1e04ac415495d91be09c402580d88d0b2bbc3428af092ab0fd42604951801214a429f466b80ca016433540dd81ba237a2b9c5150b0e15ca4a4c87910a1235e46b89e68e171c2c667493d8e1633322bcc57914cd02260448a12911322245104939838a246a49bccab096232b2497c1ed123a07c248fc4ad093a23c218ecbe3063a2f9248dc517067e221248bcb410db62d0a489c68b036e142c487c00509f124165b8826716dd240e5a68b4f16822d0c59a8935165924065f1879317c91b1636288e091ff02fc46e48fd8562110a47dc12b088123e61dc83c70cb21f6247bc8ad115223ca47ac8e70c4a23cc454889e91df21fc42848ed91c2026c287820e84a7056412947278956053c23f463d8aee1d92137c63d0c8213aa133c26704de238439388de91d707740ed84c091d316dc2f448db8c3e19ca1cdc39b11c90c4618888e291b3193c32884ea905712bc41546e78a2a15ca2adc64b0c8a13aa2a7c8e10c2e1b54364454d8dce2382070c8df0ac22444070454990c2210a2a2c393071e23c22a1cbe3065a2f92005c54511b2150c2a48555153e15340058a390a9e29045258a528017292c2ad8a5514d2002c54048d982b62b222a2cadb15b223642a28aca91b3155454d859d0b4e16560ad8ac68aab165446c857914d215542ad8a5691b329fc2bc8a6514b6297453e8a71122e29ba2bcc5551496294a2abc547147915562a3854f1485151e2bc88d911b615542ab88d70a8d236e0448a1491b3222451148d791ae237c4f2858b13c5235e4f1805313c923565bd800716f9233e5d58005175922c645888df18960f8462448b198920f746254899994221a4651457b99d61504676455d99e6002467a455b8a9e291c2ae88890ab6289a2a7c57b113202242a7489991122892044ca0f11ba0224508489797420acc5cf420f841e238244ac3e70c4d2246470861f0e2e1b32447c8e706f6223632c889a9113287404e8a1e8cb7238430f87170cb5221603f807290db239c45088a30f5e0dea42bc3f3052610ba427c8e7115e1a54450484d85560b6414448498dae1b542f1484790c2215a1bbc3e9089e10f21bac8e111be16ac2f583750d950c2633b837d0612142a1b7c8df06de0ddc2f541b9837223c21bec67306fa19da422c09309f1159e1a28566842f085c470484390a625e442d44d389a6239a41fc8df0ba61c6c2f4483b91ce230444d4199870206641c3482b856210e2414c04d0615209e48681ee904b086c08881f09047139c10f81ec904304a410741bf837e01ca40fc48907e6109240ec3eb084e206e225844d09f1120e241848b11e11e8e4718311062a24241ee88de8f331e643d1850a86bf237c2f6835f0bd120661268257126e1bf240bc4dd07e2136210ec21d09f1205604380be902721844294811822619b2407c44d022610aa406c2691017052c2ff48098562238a403c2a908962016221891f08791fa629b844d022606bc0a3474f866a1d3a2c6c7e90fe623ca029c0530b1a238a378c5070de1200e3d885d50fad19663d88658805f00bc46e48018f5e1f62385c70b11c91f1e668851119a51f0e3e387c30a151cce39984ef06c50c3e18788e28f7f1fdc3df47ff95ea2c2a3e7cb4104422d0a3e6c5ab0d95037e06f88de86f30de4470475187d21d42353c8e10e3e16c435386de8f8b18643624625917218923e0c8df04d203823dfc72911a51ece65a853b196d1eb6498824c8f57307c1cb8c208f43237c13880e08f3f038446f47238e3e1c8c2b0409f866a134204ec09d013e237a3cecbff18151e6e31c887f10a91e3e62a853918ad1e3643f885c8ee733543b940db91be09a406d478587f613323c1c95109a91b3e36788e08ef30fc426746ed8dda337a3b9c6ed19b91d2e3a588e487bb1ffc1ee88e28ebb18cc30d86228ea722ec45a88f28ea3137426b471d91761c7446946df8dbe23823a7c4dd09a11d3634b86068dbb138426944b591961b72098c4b502611d2e1b3893f06d11d2643f88548e1f14ec387472b990e113c644470f8902111c24b84b68e1733242788cca8e131e1c4b487848de3070426c46ed99b214f466d46e98f5e1cbc39646e78e3e1b7a372c7590f011b7e46186dd8c3e1b1235fc7ad0d7d189645f88f286f71a9c35284ea840304b4100862486f30dec1bc86ce8d8718e442e46bf8f5613aa35cc8e10d9e260436346b58fea1f6a340c1c7049919f63c6878f11e5189631288e08cf3) (ReplayFast.packedGroup 6 0x291e326824c948b096c2ff497592ea2382521c4eb0c8e1b9a520c8e10d9a1b2c30a85ab0bc528fe28085111145185e30b86cc947b10e41c0812d013a1ae251dc1d313e128de04e80970bd128d615987bb070121c64388a3390be216a518c703145f18d437e4a2d91ba00dc07c80c0941713745054a2b830224640c3421591ca0a641c8836a81fb027406685e881f703f407d88f0823f238410d811f0429191e323864309d528a60aa84c08e671ccc4724a27813a026c2f44a2587aa0ec2511c26104ad28862a0878107de0c2250fc5770dcd28761f683eb0981286e01888149433049c29c49ef869227ba50bc64910fe214250ac50b0bc61cec4c24a138e621dfa508c7030c7e1bf24bac5ab0dae1b3c4ba86ca89e313c426e85f28a27141c28988a2941f22bc2f844bf8e62266a10bc4bf141508564708215122a085a506c4e1141713c42f8495587e6255240ac81511b92826472840313f2020c3a5428f851e0a22503c031029a00b2502c2af05111d463a888e69407100c2fe8a01822606124ffc71911c127f60ec81d7098127ee1498288880706740d085fc824b049429c44018806100426049238926045c0bec17d124605fa4fcc19d034213e24fbc08706c527d61ea83b093e7137426c49f184c2052c12b49ef813201ec0df49ed821605fa4f5c3c711c927a617082e30981279e46e803f0fca02fc04388e493cb08e40f449e3889213dc22149e191ba031448580c093bf143c094843893bb13e440d811d087d276e46e80f313b3020c06149d798de31f22d4cc65188216a24eacc231861274e6018c1493a3300c60849cf97ce2fe24d1cbc317a916665e18bd88ae315c42cc499f968a2d5a489cb4516b524162dd8b3091af2c7459848d5963a2cda2cbc5971615056e0ad8ae6919f2b3c573489982b62b823c3cacf15c11d363968905168d1cb62dd88d7166516ee2dd88d5163d16ee2cb88cf1619167e00088e30e821e1c3ab872c8b2f15442cf8af68aa3056c2cb8ae28027145c00985bf0aa1056e2c7815b15a101ce28b807d03a201ca2a5c687035e244a13ac6430a32186c307874c84030274133820080af09d402b45478a8e29842a5889914ed163e2a3858f0b76298a385c99f0e151ece3d989a2939b267c4d149cb9906324a4e4cc851921271e6418c90938b31ac63b49c398d631d24e0cc390b7126fe60e8c2a937b306c61549bb97fe30324dccbdf17e126de5f08bf0936b2f845f949b38b4a2f322afcb610abd26c65b1855e935f2cfc5a849ad967a2d424d5cb3f16a526a658b8b288017002c58149a780162c022a3c9a70a8e28fa4d3ca3b14a11576671855c8b4f33842ae459d99c6339a2cacce119cd15562aa8aea8adf1554574400b8aaa002c57645578ade2b4a2aac9a70b2a169c2ce85570aaa2a724d3c56f15ad26962b78ad48abb33942ae46ed99ae1bb2385ccc70e15268e662870a927b330c49e49a1998224f23d9cc9f0f65267e64e87b2912f326c44b48b19932225a444cc97111116e662385b88b6731142d9478f98861e3c4588c4e8f1f1e3c62d45a5973a16922d1cb9b0b45166e5cc859a8b332e5c2cc455f96da157a2c8cb6b0b2115d65b485748ae32d9c2b84905965e235e58d88d59612233e579859f95be165e0ad8acc8b1f29d42a5415b9132056c2cf8597152a29cc2c7415b82b62b0244cca5f0b7728ec526408993aa02222bdc9d3011115762dd855d0af633c22aec55d19f116ee2dd88990af633ba44cc55d19ed1ece3d98cb3113232a23d9c7b31979225e44b8cb11132329a44bc7b3197522264448caf11323292444c7b3197116e62dc88b118a516e63c78c5e8b6716cc4588c508b671e3c62e45a98b5222c462645a98f1e31622d2c5a50b52225c5d445a9919e2ed22d2cbb7177d168e2d185a5112e2e9a2d2c8cf1765168e5db8bbc8b37166c2d188971749168e4678bb08b372edc5dd45998b32166c44b8ba28b37233c5d74599976e2ee22afc55f0b3224145bc459991aa2e122c8c5b90b2224145bb459191aa2e0a2bac5b30aea24145ba457591aa2e022b8c5a90ae224145b9457191aa2dfa2b7c56f0b4a155c54c859a8adf056c562454b8a96168c2cc8591152d152e0ad8ac2811315d444480890ae2152c2b788d6933b00fc46e43e18c1e1a6c13e43dd87ba0f8446f499b80021d04396499982b209324cbc51700f601ca426c50111f9209e000884c820b14641f6810d0209209628b809500e51d3e10d8111104e209226bc8e7066a13743a7893309ad26563a788e6910321e4440887f1012110a4c9c517013201ca0dfc517037d204622688109323145c03e833700e5263e28c815f024e0412469c00911a51efe00487be8dd3000437446e58dca238a38ec0090e39227647388af1139176e28c85da931b0e1c4a28388910b145c04b8337038a22124c5c06f015a0e12488c38b12220e124b7c7d912de1f72492c24d124a09420a3c537089a04840ce8113028d134647384d712661342384c70911c502e629080b889ab135447344cd899a239a466c4d711cd1b3636688e08d931b2447046cb8d962382363c6c711c10d8e1b188e48eff0004396453d8a7a23322a0c77f11c514d62a085348187030c46e45c98a421722097c12d025d028604e80a08513000414445f58bea238a4c2c78711c51e063c088e28a73))) (q (ReplayFast.packedGroup 6 0x17ae46f853f12d617aa5f9c1eb020607b25f8c12d0c3e10f25f3c5890a7d2f8607480eb11e12f7e0fb84f897b31c6c5184bd5813226423bcc8e709ba1de25d0cc79138e27343768c7f191a22c44d0877317112d6e05580a503d12d5e0ab817e9137239c461889a878f0ee41e387dc8b1f151c2c780ed14b52a164728a8506c12a464728087174213bc542c94f06c529d63fa85d30fad0e763f283dd073a1f724e0c29d0efd24de49b8a748e1724dc38549a5950a27022d4cc63150a16a2444c93711111e3e542878e8e9b2a444d24571951215c22cdca890b35022654880890e9a2d6a2d1ca890b4526ce54489b28adf2a442b745579522155a0adc0891522056a2aaca910aa92416548808912091cb654880890e5922660448a9111312cde0448a910e9a2d5a2cbca910112165a2a8ca91011215422c7ca910112163a2a3ca910112151a2ddca91011216ec59b49a9801626a24e6c93713991ece49b87b2912f24dc44b48b1926e22c24e2cc631389270e63189c28b672a142d945b9950a30ec2dc4bcd98c6319a5e1cc6318d10a7614e88e4977f2374073803701892ef6131860288db11b44348854977717343d887d6977313e440d8299084d01760bf805d03092ede0af816309812ed60b38169098123be32688ee97671f3c5a646eb8dde1bac2854bb187ba1fd43f888e305620e025d7c8df07b603742b08097009a13025d6c15902fd2eae38d86490df9248e01e89229753239419885fd0e952e9e01980be974b238c2c488870a812e8e5a0823916852e86472808709de0d825cfc8e70d4623144514b9d8d4623825cdc8e11186187c3664b9991ca0ee43a54b9784c609425cac15904a92e4e46e803d078620521b9c4ef06e5075634a869911c20754130825497230c745eb8bc1178925ee363897b0d892e3e46c885094f3219c53c4b8d8b561b2235ec5f10d7a227a5c5c3d106620e02549c3dd0fea0c2a4d3c86110b5002e54889a70016069456e400b8ade002a548ca9102322a4a49bc93711c621fc656408981122372544ca8911c92a1654288dc971333a42ae4b8784d22a325c2c06f00d6030a5c1c15716192e0647388c30bcd2dfe0ac8b7d894a11fa5bdc8e30fea2c0250fc5d10b06287a5bcc8dd006202fa5bbc68515952dd61588b73894a10e25b8c03109122dbe08b817e96db1854343867a96d7055c16a4043808600bc016475191ce14043a844b38966129c42a4b69877e0f144784a01833a28025b3c3c907612d8e3f283b912dd2d8646e8a1b152d2d4e560821509f12d4604e85b707092d1e46188a4968b13ac2ad8b3c967f0f743f8838a967b17442c186e6966712cc253885a8e6f0aa41c889108e5f1cbc39b877e81db29c40768a6e96632374226844b1036171c01789e0965f012c02788df0fea238a58fc3b907612c7615883d107152c6e2e685d109d52c5e275861d0c09294652888e0961b013416a4b0b90fe150216ac03100590b4e16a82d30bd12c2647388c50be52c0e46285110715295647085ab14a92c06471887f0b12156c5104af7894e11fa55dc861157521ee45f887a95eb219c3614aed85262bb2579c8e310fe16242a04aed855a0a22575c81b0cc12ba6046807495cf0564127451b89ee146a571c13709f12b8647088c30c2d25964b2876c95bf0c8c27c4adb8a06136204ac09500e52b6633f850a86e7021c559432f86e60cbc2c94ad798f6322a56ac121089a1982569ca6d09ee1112568ca6d09c6146a567c4e90a692b366098c248f9b23842f188490f99151e52585468af7020c4fc40898af600fc0444ac9978a2f5a563c14b157d2b1606180bf1316016c27c4ac38186016c05f4ac191ca020c1ca874a834b2bbc0d28af08733307c1cc8c20957f13e44fc80371455297e471879114bd250e21e894308812af66388c7a957721a45544ab98a2214042f94ab796322c821dec8e10c2a19ec1de86ce95472a8c4704ab591c2185436683bd0cf52ace08b81ea9563137c26c4aaf81be06642e34aad81ce237a304c26f0c112aae5a086e316852aa608b842a87771b2c1dd86c490f721ec4694aa790ce214a552c2af08712a8e30a8578954309741368a6c889313dc224843c953f084422084491036111c11188f0953b0b7416b84c09537073c0e884c0953309741274a97838607142604a95811e02e24c1c8e30f02260c2e24a8f8afe1e02546c14b049d1e6e433879a95172bbc3438af094eb31e439589c718fe323453a4a8997260a745ca4a8785261302542cc3d13d630fa536c44914d92a0e2e380c08c13182413e42ef8c3e21e446d82ef0cf529ee3698a7a92cb25943b54a818b12237a30bc8e10daa185a079ca7114de03cc07c84f894ff09f42754a7d91be09a406c4a7b8db223ca184cc17184d01d603a897885f3309c61a42c185820af417c8308940f013c503473991c6178c2858739130929e6137885294bf297c4714a7798e631fc646439b873613e253ac9cd11621bb44d085950ee6169a539c87d12e529b622388f094d71b5c2854a6984d623c2533c26311bd2996433863910f22152531c6330c6e13aa530cb211669297e52c898311c6160443f85c494b3238c2c0887f0f01295e3aa870894ab1b5c3654a538aee13aa24fc447093e1102528c6d70b5e1b2a527c8e10c2a1b543664a4d89c2133a524c4890e4d) (q (ReplayFast.packedGroup 6 0x2f8c5f2854315bd1c06380870711e5340e2eb856a97b3001428542138d322f62107c8e104c6084c067820e96e72dcc2528d0181fe110a10dc21b03dd33fe099842c9797160c5e5463384c6083a306c2a3056e18cc306861914fd316e0958c5a843f087c10c88f099fb023c3cf4cfb90be21cc42e467f8d361a74275463197c61e645f246118c221b5433f863099f3238c2578051061533de30e827c99eb21a44294b478d2a2d1a57ecbcf1145271627984dd114115564e2855512562b922aac55515f924ae5778af112562b725facbf717ea0ce44724cf382b225a2678c4f306cd18062fd86010a150c8e3c9832311c512e627984b9114133be04381eb125b24b40f44ced807600ac0c34c458ed2279c3b64bcd877231124ffc26704ae093c0dd89fe8b8323742e084c0961b21e4430885c8b9f057458645cb8b96173c27546a18346067c47840a589f2087404280a50d422f3405c497790b625dc428455391be0f542a94ceb905612bc1588ce992ae10ea673cacb119e2be457d81a515ba1e1a3d6c7ad049d3396463897299c7230c34a88af1149338654b824c99bf238446186950c2e29ac3664cdd8ab619ca66dc5891795288e0dd8a228b1721fc36140538b16014c46f4c37810e07aa5e7c33911c92f2e38f88da978707bc486c90d03e126be5a08235168513b6276853493570f743f885fd1319135647384df09a924d64d789ab16822d0c59c8b2d126a2caa57fcca709ba134254fc33906621f5a544c1c704ad270e47385f11302227a4c7c10f131d16e654f88e08b4b16e42d2459b8b72270a2bac5750b3515be2b78afc938b155457f45a5978627122d1c5a3151216945e74bc98b462f2a445c5a3179116ce61b85b2896312c444588e2942b28544714cd9856a0a5c6414a9580422a5266bc87915e9319647381c918052bb64b084c112aa319250fc53302ca288a19dc2d706762bb24fbc8e509de27da469c87d11a5055608381548c6f18dc50f4cd590f221fc47182b1096210e2523c649148d28d62888a34947714c451d41bf866e1a8c0df809911c106fe35188e100fe06fa4fdc3eb055e27ea667c8dd07721792009c00d00252c5e15d8b169943012c65049938f5e284a1f9c3f306660a4c413416187fe058234bc1d10692264a0f3c19703ce10ea31dc6970c1618ec13e48cf8e9a233a666c2670e3217fa665c33107a20ac41c44cc991ba03942f249d993b22372663c8df011e0372662c3311639330e133826312f725ec4704cc19182227a65ec8c50be532ee1fe83ff098132e634c85f0996f0a242604c35986a16ca65ac5890ce5058e0b18cb3809e00b2658c4eb0ab618643488caa995f007c00c85fc96131a545844cad8c3232ae307827c8e7b1cf4177850a95b7074c56d4ca9962e13aa653c3f707f21302652c8df00961f02651c3d707612c5e15b82a30d222c5a483c8df01ba241c06f49a5934a270a650c14d05a930ce2a885970ffe069456e479f91be0374484879e979b01ac03881ec95b330943c7cbcd18661e3a06dc8df00a2036a350c0a9015e07b2052c0a5015607b2341c68315b11a7e350869f09d5327e3fa87d685f3305c17c85b293ab2404471494d97c625345f2432b8f260cac47145a993aa16a264ec33511c9254e19a88e489ab239c267895309a9326e4718c998fea1e062c487808bd3237c3fa85e8992f193c4284c9390d2216a4b8c6cb12e21b22648c44d0246250a643c8df04c60372642c15302ae1302641c87918fb156c42840f794da03c407b881a83c7078c27c4c7b83d6029c0f74c7791c22cac48b8b3516912516253843f128a31625c4c4ef010e07ca2c7c8dd1496163a53bc9b316ba26e42c8879d0b4626f45e489a517b6270c5f689c717fa273460386ed182e2e246138773186a26842d988b1178629da0a2c7e511ca23745fc80830062030c056874b028a01a42604c75806e06840c448d38e52234a54ac5c71529087610d821c817b237401e80bc98e7138426c41bd887206f42204a1b91ba0ee450d88dc8cf719fc30a867a896b12d44704c6f8f4a1ea427545a18f5216d42d0445189de0a6444a40e981d203ac22885c6969f174c6344903969e240c5958b3498d70cd4283881698d31e9c3f887d698cf06ec411494191c60c444a0830e98cb0aac19989fa940b0ff45024c63805a1302410c8e10a1e2082375cb410dd62d0a630c1b1036a23c262fc09712f131765e18c7291a30ac4488486b8e0a21ac468493b92760d9a62dc4a708713166253844098af175c2ea84ea98ab239414c8c489433021c472416182c22862629c7e506cd31463518c4f918a2292626c2b31221312e1c3894107093126472836b12160d92623c29909f131163f287d89887027404d865a9883043c0f547438e861dfa61fc8af11491d163a18744987b042c0f547458e8a10e261dc1b1036a151261cc87915e930c6433885c985b1f941b14c2b89d61d0c3bf4c2384ce1b3260ec8e306220c543d189090fae174c46f4c1b918222920c1c06100b6060a556c5d3155a2372374c7350dd1305608c818298231c0c0c04155823a055429c406f8ac201bc06c4c0d8bae1962605cbff0aa6066427c4c039186228a5ffc8df01ca024406e4bf9817e029406041b786620f4458f41af95de2bc40d781b709f103460bf81010301032606880c91319) (ReplayFast.packedGroup 6 0x45c0c244cb91ba242c5df8674898f132c263824c81a703041cf80cb01a6066234bc87f10a2192c034832911c231f44218d3d06f61ec428b88e511ba21a447c8a0d0bca021c5bc8ac310c20c1c08b82931a7e2d8405581f28bbb0ccc26042fd91ca237402e817f006234fc00f808313b22ea407282fd11bd0ea619a8674865301a463e87b110fe21443268a17108634f42ee88df16360bf43d888df0fea1f7c2c4887f0c061eb413383ad075217a451383290a260e0415987590f11177650b826310fe2144326860285fb2c6c64f40bb8fa60e02034c7af1086285c47780bb11be01a43e482fd04c6180a17ec84310fe25dc05d806911de218446f88690f5e00044a78843142e21fc4bb80bb00d223bc34b82fd10c221a414e830711c90bf63d7877f0eee2f443b782b307ba303c47087c7165631e4430872b18da24046178acb0aae155446f8a3914ba151c6738b13135221a45aa8bf7000232544728c010f561c243f2876311ba2f0417e85dd12a632fc53b8b61160a2c3a384c70911c9253e3ee87e501aa239243dc8110ce91f4e4a783828f931cfc32e875f0efd035646e88850bca2054664803101a91d5e0e383e909be31ec40d8aba8e13045c183817f05361b064ce876a8d2f218443487af13360a7418388e485eb0bd445146758bfa1cdc1c3809109f11646086842480d3210c50b887f10a223bc4bb80bb00d102a61b180a906d515d609481048ae32d942ba455f96ca15c2218cb650b21108e5b289b086472d942af430789de045c21189570849060e26e83e90859035664c84c1021a060a034c86111be21a434b87ed0fa61f2446e87af000201a446e87af00020acc19183a107460c1c523824f01aa2dac54b4069938223945e686751a360aa4560839f006e00c42188c9900d2317a34bc8dd11be1a5c1dc88e48d2f237443088690f5e000443f86970e7e27043bf8d4711ca1d5c02987090d8201f4218817f021a1cd2360c0c316f22b0c0728c9900d20dcc12682550a62098c36046978f5e0004191877f11ca1d5c34b867480d323940e48a0b00d20d8a39aca9d18c51b0647086bd918a1a54451469785621c22191c8dd0f5e000415982fd11ba045c0bf803119c2286454b83230186032c12a42fd947e352c17e81c909e6045c50c81ea8ceb0f5446e83310bba28fc17e81c906e5177646e83810e6e0e7c01b80311a42025c64c4431806200dc041807d19310e7e46e80d115050bf651f897d1a9502ee43f884312ee214447780bb10d20bf408b817e860f0e741d1839f0702291c0e48a3e85fb23742c4887f006e00c417e88dd10c2217c018809d0b121fd443487af000221fc18388e511ba1fd43d78b631a9a2764159873f195e0cc44c58389147e0ea40e48a46860f25bc64f87e50fc21d6437285dd11ca27646a18789010602b4159873f0e960cdc19a84c1143a04343368185060e28fc21881c90a710c1e05680ef013a21fc1c183d9060e03dc4ef843909d223840968127016631ec43d86bd0cea1a2447b42fd90c221a43d78001013a23945b18c99066e01f44c880730e96072447588e10bfa280c45185ab0e3e044c36082fd03090c8e1d483ad07010bf62a5867485eb25f444f40bb8f5e239405d8b6311b902ee3fa887f12ee23bc50b88430f5e0bd417e80bb1a92237205dcd4d11ca0cc42c487f5108621a443f88ef00021cd419188e5108621fc46e80bb1a810c8e46e8d4116f200dc4308c9917521a5c29b881111c218041f4871f1a8a164c0e4806707aa28d445142fd91ca16243fa88690f5e000443f896f11ba00dc01888610eb21d7c372878913361cd417e801f004227644ed8b851582171c19b85930982099c38f882085fb0acc46e88e51036326419b807d01861d2c2fe85371a62204430083e91a8a072403388a3147e28d4183843a85eb23942c487f5108621a443f897711de1ebc00082f50646239217ac96f11ba060405f8bf902fe03444f0806100fa13e437282a7021a206c14c84c10bfa0b2417e82f5005935362c4887f0f121d5c3bf4d4b8a22140444f4d49803e006447280831751351e3c487570efd208641081cf11c1351612a8c5f04ce164a64cc4c1021a34fa191c84310d221fc4bb88ef11ba350405f8bf900fa1ebc43f817f0302034403084f9021a206c14c8c990eae0c8c3bf82b307220b2264cc00119320a9c54e8c6305fa17f41644d4393361d043ab87889a8323740008d27018603044ec807d006213046498861021a34fe50e881b0cd934f615b8c7c9a770ccc69cc2a1051134de43f855b10b934d643b885a9a670e1c1c283dd05662612698c0b7016a06122bdc36b06ce0a542bd4d2f8562213407f84389a5b238c3fa8a209a57071c1264d2989b614d2643c09b190d349e46e803713c1349630c83e098fb21fc63e4d238672239253bcb65164e24d459c855f156e29da627c7a7189d34861c580770701347e280851111410ed61da83310761347632c851915d9346e19883390fb1346608b8a9700fe07aa68bc8e70f4e228a68ac2bb056e162466e4d13839a0d3404b8996956f2d344818917156d344646f805101c1308e12787ad1845343e26f8501068e071c26c4d0d89de07aa685c4f3115e07aa684c3c311c90ef647083bd12da2ad2683c5890e360df2682c7cf16912f8e38f861f0da11c1e58d8c688a87)))) (q (q (ReplayFast.packedGroup 6 0x2aca17fc2ff060603626c9c7ff11a9267e48287cf133d364647088cb0b6e1c7c566c61f12f516ce56685b297f70e7c2fe4041808213e25f5cbeb17f5363e2e38906926f317449b4bf58c922fd26c6cd791691362e0a58d89900e2afa589cb130b8e0aa44884d87855213e26c2c8e30fea2bca6c1c5e31935345638f8d149abb29c45378d5d01e5358e1ed8d629b0310b448c84269aff09a412b4a278292289a6bec09d0b8e03722a7c96b0a9d35ee29b85429abf357c46f4d79922e2cb26a3c07d18bd34160028600921f351c46f41d78292075a115cd0511c1089e5a08b430dd608ac113890e9aef0acc05d4d0f8a62343a6bacbd717d135ce13186029ae3334c3e78b4897432e8446f4d6f8062130268ac6191a2935561ea8d549adb0cc42a2898c89ab13544734d6b866215141c540f581ea03da6b4c2dd1705359e2ad885096bb2d7421841e380ca078a57ccaf9161d35960a9857486032a5c1804d63869a355204fc4e1013d35862a58af097d32fa45fd4d5f84e215b26aec5370c01356e0e581cd0981356603880af1895355e01f803d0ec9355604b8380927b1ffc59148d78e3632d2444c7ff11ad0e1e2fe83868ee7222449e87729aa72fa45fd8c048cef2bbc57881af0a4219da669cb23165631dc59a8cd2908b304c56c438787160e1c152884496b32d642b84d518ffe2c8c59a4bdf871634845ef4d4f843a07ca107c09b041d257604d895c9a9b0aac1444a73812e0362463c8c714e5352e04889068f43023c07287a09a9318fc61841d783ae289a6a3c09b01b132c646f83dd0fda03742e38b13196134f602980e09963065c1c14cab8b8e1e7a18ec31d1781273e4d189ce8d271a4434984ea946b2d0451a8b4298cb071c0dd8c6511c114e608785388c6718cc4704c338c3209f25fac7170df92e865f080e094b30724351824c85830b0452c4b6d8c8a1864655468b8b0e32c2343c86110b919de343868b0a150c06085853885d30ba41808676949b239c19e8a4c8cf72db433d81848e771cec285402f805e34f259bc10d17592ca608c81849473096c12749a193421dca02ac05300a928365068a3918652a0e5418ba0926f2a0c49b49cf97ea273a044ca39141a02224ddcbf513751e765fa879c82b728e40ad490594722834482472d9472283439648999472226258aca39141a2cda2cbca39141a165a2a8ca390aa1151e51c85468fff28343ff45bb941a28e42dd400b941a002c58a8b288ddb2a0c376477395061dca5fdcbf517f52c465068b10961f28345874bfd97ea2ff26a2c4f309be17c26a1c19f0309259e32488610f191cee471873b142a259c2e24d418bc6260a69ec0410059337638d858319b929ae36a8a6a9a5b043429c4d2b822e137c2124d1b8ff22bca08dc11b0a71342e3e78b2a99cf04b45ba4cd396962c6446b4cd1995e342a664c33515f932e62fe88e4995f021c4724c5b8a1e316a64fc58906be288263fc7f50fb5311e2c4887f0ced244e489857097f321a44294bf791ce22bc65c4be7821e34325d9c86110a52e76157838496cb237c3fa8be696af07dc09c84f894231c643478a10962702b403181e288ab0f6422a4b07826e04cc0c34b0586be34b2083c11d020e14e2558c1171a192aa6280850f173a239a4a6cbd1129a2f4a541ccd10a22334a481cb3b120520f60968511107a250a53bc6470e361bf251ac6db04562382514c239046a13e226ac1c709a9289e0868124941b2c140e48b06923b23845968b3917651b9647386e5099910a6216891d0851280e03084f88e13141c38449d198ba31fa4d8c649129100e61e1803882bb057451449a9933e157a4cec099066e01ca01cc03905d916a64e885a8922b0e2448a838a92b32d041138b4292a7098c128494f84c6056429782568cbf0f0c32f490b8fee29ca47cc4eb18de1dfa2c7ca390b1d23be5918b351a091f4e283833515fd18ce04d86328f93222c5ed47c78f4a1dfa3bbc48915511d8e00984c08eaf045c677470987e214b41a38ab08dcb2564269435986b20e2a34bc3f109a9197e472829b1521189e0188b56899700fc01e876a898f13e414c8626873f23740738d268653018c69342c9988e17f416484f8864f0e54048898c8593206c16442fd813602ea069c57116922d62034c87f12ee2b2c2ab855510a2192c034832911c20dec5838b11165631f43d885170c9a285c5aa884310d234f451c86970b9a163c46f8ce7161e28fc17e887f10a2192c034832911c20dec63e87b11a7a285c3268697064e25dc46e8a3f0b9a237c28b884310d217fc13384c70e12229445f80d3142e21fc428864d00d231f434b84c70c960ca4470837b0f6228fc2e688df108621a41ce877707d2239440884ca81a7034c01b803108022194430885f073e1d5c1ee83d507b61f7437287e10cbe1f223abc87b11c90e7e08b875685fb32fc2f888a309e6230c63c839f0ec6239419988dd10d200c42608861143a0434212834f05f91d8e08b817e873f21a41cf8acb0aae15544d487c7181e32541ee83d507b630bc3ee8bd117ea2404430876318da2f044728c010e561eac53b439f90c2239446e839f006e00c450e887a873f1cdc06884cb073d1f2653d86ce8eef21844214709898e17fc384839d1a56131443084f310d2203c26588e48e1321a438480d302e6218417e470990d2) (q (ReplayFast.packedGroup 6 0x36326eec87915e92abe6ee84f883330ac45b94041833201045574e118ae22d625d1c8670b15295e5d181ae8eff021c46e44ff89f2206c27f466f8fda197439f8a570efd0bb63f6866e852b0a541764c3f8d3230fa707c3dd078d38361388cfc9c172b0c2fe4e098fd623ca703c8e505323792702c8df0982012c070421f863e087a701c087187a3752700cd131ba937f646e80d11bf937ee2eb85d51bf537fe53a864f0ca219626fec5c713c137ee2758659133537e604180c298571e9c6154df7877e29b22bdc4030af537564b08dd499c719646714df5811601d26d6c4890b21229645788a4955f2abc46f4d4791be03946d64cb380fa030a60dc1bd09f12a566508d47098108a64578b3a84472a54111822911e12cee3d38c1a966f186c6cf4947822e207a200c3350a0210040838674861b251c1864827878a2b3a3cbc489166d1e564738501080213422acc7970f2a1562203c407104d2c865db8cb2956f1f6c46e808318a524ee472893b06c901de590891d16762ada035c06b00ee0d92057c8e30fda1d1c2a040a7815e029c1b2435986a20d626e8c333055e24426bcc3950122039405c45bb90d2219c0c244e589ca37422b8c58f0e9a2b9457c8b230b7615c40444c5b855e0ff462d4ca38772328a41cc83918f11cb63968d789a97237c0728d4a9be70a644fc4df191be297407688988eef0f9c40d87769297238c186894b0625284e3a08a129bdf239c32c85f080ff01fc4bc4ded827203fc1084c0391ce1a8c6014deb8d46228a6f4cd23066225ba501ca2b01a2280a41dc8e70f4e20ea6f3c8e71182345a6f2cbcf0722312269ac5fd1891342e05b813504212e5e50e8804959f124456748d590d2122469a41e583ca093229ec8f70a791ffe0dd8b968113163c3a68ae515f21e1c3ff88d516321cb40448d0b1225378e2448b7e9bc32ed44b44ddf935e0a7a3cbca7b0f2e15626a6c5d31a99377640d8d8d854e110a67fc115089a109a56fc3db0ac90cb61968ade93cb33fc212430f822a08d40f44197861e065c1854081810227926a6c7191b1928462e98a10946f28dc4c84345868a35326edc79d1379376610e8325043d375e0a789f9033537562e784c094d3096c5344cbd91ce1a8c65e4133826607a26e8c23303d134be3f885d30fad2b5e63c872b15ad14f629e88f2846f099c30b4233846e08cc27c445b88b612da62cc5011a5d25fe46f805104e23742363c0eb07c913fe0908c5888ab04840cd43118d8e1b244bf88e083bf02040624195832a077c18841cd89fe11520e5c1cb039a2582474c71911d106a629781a899fb237c0728cfc9ba7048422689429ba3237c1ed890e835305941348a88834f069c0d484f89b9f174c63f4cc791be03946634b49969210c25ecc6e117b228a26cbc88b1b2d373611686069b97355c0c34dc98df621426e3c03f148537162db86ca9b87239c35188c31141370608c8bac9b7f006c00c801d157d2fb65f689ba962b2c544828917135136f62448dba9a9b0b5c6a64dbb822e06126dccba3180d36de47188df0ba616245824db58a8614843184d9d8912045c5d649739b3a309a3dac7b514a1232639f8d1a8e431fbc464872112e536ce434885a9b632a5c1264daf8cee2412540ca97049917a654085e8885f122408b84ef085d1b3e04b898c8b9317ec2e4459d8b561b3a2aec59d0ab936b604880de96cf23ac6bf43b387662d9a6d5c8e10e2e1a3c6b04da9806206025d2c8e30e8e1fe45d24d79922635e40444da78b120d7a6d2c1ab09f1368e47185e3142a15fc2fa4b0591c6237c38d87f5160936860ac87ac9af72f245ed48259af618c20ecc1d91049358647086150daa358239cc8e30bc61ce42c089829b3f191c53f496d92da1b3a66eca2903d11bc627083350de11b760e386dc8b4f337446f45958b2a169a6cecd71182d1b7619a86dc9b37030c4f58d5685d30ba42854d618d9e25b45274c7798ee2d62526ca710c0229ba4adca4d12b63582267c95b099d35fe0a58d7e9b33151c3c34d9797b635c65f68b0e9ac30cf436e4d2594e203ec5374d198baa315c3238d2499bb025c06f48d596322c8446a8d70996f2f840614c199832309a604cca1196d06ce57781b315e12c5658c872d1352342c58a4c079ac22bba5fecc850bfd2d7e46288a48af723941e1857a93670ad414b8cdc931f00540068d188c1b0aec352860c8b470fb40e1898e86470c8c2d14423884626ca376c32313651676376859c8b2b1bb42ca49bb97fa26ea588cbfd18112c3e5fe8c068adf15bc58845558aaa2c42218cb5f08612bee57d8b0e99631fd46584d33989634ca57fcaff11cd29ce53988de918f1c84463409f813e239a6a4c8771a91253e0e9894e9a37346c4714d3b91ba00dc07c80c48e1307043844d0f87d2343a679c53319e5084e2e98212952b007c54a4451804200742284b6d87ce053c2448af6943f06ec50f41d787f2075a348c69116d9242e394890a99a70a2c69d433b87d60cea0aac3ff02a927ee19989fa8ae315c46694b57815e2d5a4cfc03701ce0684022806c8abf267c2af4d0591be2f8406e429f94e229bc68280f285130a7c1444a238296288a0a6c14d0292130258acb150abd2b3647088cb0e2e2b326cac7171b1b1a3c37e48ef9692244a2b8cd8d11dd022604485709567186c1f0430389be) (ReplayFast.packedGroup 6 0x5643e58c0d11ba347c25c8caf105a100c6198831103d20b667883c5195e23846788c49077e0a74350881f9866183408b882d1b9519ae03688e102be1be437d852f0486092447385d30f4e1ebc6068bcf11be237470e866b1a3e334408c86088cd7146446e88df094e1cdc3358519028604b41f083728cd72a541fe82af1ba230dc5fd414391be129c0a184c11c0a012c0728dd687bf0f7c4a8406d8376057c0958261094e05642e988df11ba01b408288e515d6316c4ce80e51c0901b60d0804501ce00dc335806c8f23126c25488f082bf174c0af852f02b2237c1348a888e4f258439347558f2217d2319ce0b06cd11ce26089551a59063646e8b6106e5057e0c688e70df21bd42e985d711be23746bf815f09121be42eb85d311be06346bf86f50df6319446e88df11ca239c0ac8d230cb211cc46181bb11c111ce45089c51c0e186c216415f94463194470865911861874472815f0d9a045c1cf808703d2381c514445d8526207a216c8e504fa188c08c86b31402189c56386cd153625b40cec293014d063624485330df2175c2e98249048614a429186fb02b2067431988e511ba174c46f818d01c20394075875513f21a84201842d0672138c62a442d91ca17c444d8bf709e623840938bd50532315422e8333085a13042398ca08eab239c472818d025a174c5948c0d18ae226c470897f121e238c1ee88871bf61d043aa87dc8c6723941b988dc833b237446f863311ca0e7c1b988e511ce19640ac8e4f033a186c5944e4f8bfa239c32c851911be239419c8e1d1c9e381c62485c71ca118ce44d8633114539461498e049c9f13cc4e283cf0c67144431947558eaa26120c6c12d11ce23742e988df009606345948c0d18ae226c00088e1024e39365ea84c0965309f43118b289c9721fc3394e4991c60f6c1588cf8951f238c3c88a8e95d70f9c5754cab91be098c6554e478a060fa46484e45990a0932720c87710a12e3e15a829710ee2e3a60dc1c91c8125f64608c1b12fa228a721ca9704a930965ea8aec8f1f1e3c3d58c249c8313244514bbd83921a641b947ff8ffe249c5de44cf91ce133c2694e3f87d224b271ec7dd0fca1ff271cc2b107b60e32496c4f9103624b271ac12d02561b1226ac8e707e214bc26a4883867a328a310c589110e188238ec8830e3938ce1388051033537e624488108ffb23742e38df909f11c763fe871c8a27141c2898e118cb2239a706c4f309ba37ba6bcc113033a06124efc2b113bd32e600f8019179e32e46254aab8d462fd2526c2c5058603b452688de94cf1f3c55588e0948713ac2c18a429253014c2c48a6701b11cb629788168adf15bc57785550aae2b2c4948af08083010446f40898e5a022259bc2a3166d18261518e328b2f0adc30445718b2e15c2590c011164134062cb8e1096bf1e9c5af4085810a2392660ce0d11bd307e16d8bb295bf2b7c47148e991d2237a5ecc3c51a51256e4ad88e68dbb1b74473478391ce1e0c266497191ce22844c485f0868725c447041d9868607624b6c0831af10d361a681dd15d1101e470896d0d990d2e1a58406940f0b7450346e38dc62f622e7c2df0b9d0e661cc8c1e8f031e044714c1b9982239a519c01d003206ba4f7c023003e06ba4edc7f710ea1c720c9c86f1465050e0a18193087125764ae88de926f31b449b47bd93f2061227dc50f100d0e9e27988af195e30f21d0c50d09f61a82039c8dd1c6a38e438d85d300e60b6c47187f50b120e8403982e1075e27bc46e43a186be2d9441f88e505c60b8454d83a707420eac4ce89e911c61fd44728589145a276c3de84b1110e143c1f3812902aa306a3decd010cd214dc15987bd1c7717f448a4e3991ba237c03982e1075e27be4f78de09c6b36840394ae388562b8c0c24073875e38d40398e3910fe214432687ac9c73238c16b82dd190a338271bc2d705ba2a6c16b8a9d190a15d2039c0730c9238d41d083ab1292143c71b8c91056238e417888dd11ca2b041648037102938e654e82db0c920b7450e894913bd38de4718a169c6b27bc46e40738756285c47182dd143a026446e807311c9016618a80590615154e46f809b0aa538ce1bd8c329bd737ac47347c38a6e1f0a718c87f186138a608c860f03dd251e02f8186924313bc1498946887f110c490843e9b4314cc6d04c2181ea38a2524c3f1149113b624584ec925b0a646c0442f822e13bc4968ab087370f9c27c881b053210ba1cccc2107320e6a717c699115e2282571c05d15c538b6472829b13ed38ae041881b085103de08c8c3281eb03dc07a80ef103538a669389d91035389e0b980be9c4b0f9c536866c9c4703944ec4de387ce14cc16d8de29a83238c43f8d4086c723941dc807d06c5182630986089c43228442784f3098d109e1498426844b171c1128be09c3f21dc4284085810a0e541b34e1d80fa317a186c8e3095e01441868cf883c70f741e887d6815302a40f1836a9c37239c3d38b9e83b301f40ec4e1989822edc027819a954f18fc553474f90ee25da0afc4f309c22282092c1bb0e9d043e0dd815f021e049270bc3dd07aa1f6a6c1c861108534066c188e2986f340421c44bf892e128c5f0410b8002196446e8c37021612fc70088e29c2b13840e38c369c27071c2708bf2879f239c34a88c30bcd037646f80eb079e03726c6c5c701d2))) (q (q (ReplayFast.packedGroup 6 0x375207fc4eb11c61cfc39887c681ef29442f140c9986632b408c8e1480eb032428c8c6f07f6238403a88a50a021e0a064c4e11c0501d628888c50f05015e1fd852f085a05646fc848909ba057c01088dd104e015c5be85d305b20b7c46f88eb0ffa095c1df826d04ba2a847128183021a0d3c6fa8dd480af009c03686f90dea1bec471887f077a0fec26e842d0912057c29088e310fe009c3f6873880ab015437d8b0c80ab015447383f109ba122437d86f50df201b401388dd0ba6237c4a788e1096a16bc465861f085a056443c8c3905de0ef40af88110a161cf401087fd108237f44f58405081a132a02ac0270df201542978de680ab2374013842d00da1be437a86fb00ae01d424484dd07e201541dc8b4f0f4e237c1ce894f10f2238436f88db013a057c02980e501bd015603a805707e21374244842d02b201540ed8d2d021a1644336829901fe1ff42e988de80ab237402b8075004e122437c86fb02b2032414e8293031a03dc28a803100aa175461540f78b7e1304475801304ae205c04e8205159903261f884891a5501d602b88dd004e1be437d85d30bae08a459d88df1c2a13cc4a781c70232238467b810b18ad015e01386f91bcd015630d85db0c463702013c42d0df21bd437d80270ba617542eb88df11ba015402b8075002a000400883fd19a60abc50284eb0192175c2ea84eb0a22140428788e711c220c448786090c3212e408c8cdd0d9903266e885fd06b60d743ca80c91a3225442eb85d509d61bec4878609023207a45ab886111022172064c8e104c6026c09281231bda2acc21e407580ae009c46e85d311be10b40ac80f70bfa01d416a80310192278203ac42d01ee015c46e85d311be175c03a87370cea1ff41ee83c7020e10b407b80570ba6237c02a80750e6e1ff40ac852f07f623ac2008782820f239c442836081ef03dc02a88dd0ba6237c37d85cf1312238a07bc5d311be22142608a9702a901d62e988df0bae1444280850f11ce238444283611bd5015e2e988dd11be015437c86fb1a460cd4199833711ce17c402b85cf1312238a02bca97074e130202ac02711ba174c46f842d09120f9c4fd881100ae0cdc1738e2b05ca0d440af859101ca01542604057804e12241f388dd0ba6237c036842d0df21bd437d815900ae090c1248e1d00ea0a641ff873680eb237c46e848907ce20444fd85c709f2278407083270062014c484847300ea238a02bc02713f612241f3881111ba174c46f805711ce01b42eb842d0bfa1be437a86fb02b2209c5be847f11c612c42518497060e0a7449f829902be171c3fe8521064e020c4f083bf0fca0e7426582230cb2178c47080f70cf501d60968e4a80af23741f3852f0a02207c4f985c711d6015601889e0804f10b42e988df0bae11ac08383e7102217f402a852f0a020cd440f89f30ea237443fe81dd004d015608383e708d601b42e9861311ba175c216847b104e01540a0830680ab239c40888df11ba015440888df05ce0cdc69188dd11be38ac17283bf06a23604550805680ab0c1c49f829900aa057c3fe8027047e024403a43ff902217f446e8c4909e6347a013c8dd0b8e13e44f08327004e0e741b0c4c10a321962173c299069e1ff2172c8dd16f2030c0728c9880af20442fe815f06c20e745ff40559022237446f893f05320a6c0af85c701222784070879f004e0154172805705cd041e37d81070ba6237c46e86fb0b9e26244714107820e0b644c488e2820f174c46f88850982056437c85d311be237437d8a01085a14641ff8c0d18ae28fc54b8993020e0e9c15985fd0be20cd44884a0191ce14bc1fd8501066a13340ed81dd12c2238c4c4c87f0d0d25460438e12921f34643d78bf69063021c46e481f8a020cd439b440191ba1be44428a9709820e9c28c8c0d073a10042f847cb866a17c2309c5d311be0f5419882db11c60b8c170842d09120f9c4b38327102232642fe86ce885b2ab46934429915e25c219cc3b90ff9057e408892c828713cc26e8cbc80db23740af83e7094e2b5437c806d0286174c46f8269105a28fa0a1c8e5004200642e988df1a960e743fe406d82be0f9c2538ad511ca10a45b6848902b20ce4487815f0852239419c875107ce129c56a848902b201b447086f90dea1bec0a1842911ca0ce43a88c0d02be0f9c28888070852239419c8751131212240ac842d0a3223942e988df04d235fc0e28830885b13fc08b8c748287174c3e58c0d11be14641348d7f073e050c5fd89c51892381c263829d0b8e207c290834d13c2344445084cb11c6184c216490f86e6168c08b81c509de021c11f8c7503d20e6c05580a70ba6243a309c6130bc520b61f384a715aa20b446f490f82823812416c80709fe171c335c04501c110a633588dd0ba6237c29788e70492090c1f3848911ca20444168c0d179e146470e881f08960a64214482d82be0f9c33584891022174c46f839f0a5e090c03688e10df2237446f8deb14161444496880717fe383c3fe481f91ca237c2e389211c0919ae46e852f049223941b9866b17ed133e47388eb099d050e19c806d11c2057c37d815904d2207c2e988dd073e20b43d38c0d0e6e1464442883109f227e408881210c1a06140a188690f1a3922418c0e5072a3744702482d8cd61b7440fc50111ce13dc2848511067201b447086f90df6) (ReplayFast.packedGroup 6 0xe5432e8c430a0213646ad8cff00810f2e0d483ca8de324845b884c0879714bc47283db07ba175466d86a3196a1c5c30f83cb07e21bc21e5c8e3110e22441028581156a0f2c3238741108109d666d85d511ca32d413a8c2b07e2187c3518aad01ca122451a87af0a7a225251acc570c8e28d23b4c7690ece0a74616456591c61c5c3238c570a32258443c88db00a6159213ac275181a30fa49dc3b91275336e4d888e5066a238428381c10e59334e46f80511abd32f647088df0136098c1078c0a996b230c2e988e111be253c4d84cb391be098c67e4caf8fc61f6a656c2bb0d7e1d0a650c8dd0042007c2e389e0990f239419a8d34843b045410e8b8898e732cc46e470d8d1e1bfc38647cd8f9a2382635c52f18d5284e3d78a1298cf021c686432191c60c8418a460b89d6182c1de4c6589c22fae29783fb09b1268e5f48beb129a268a62dc8e5078638b22f4c8df0b9a16c42f446e98dd213aa50ac08d0709160647185e30bea221c2c08a14974f237404383c3174d30e61fd852f17a930ae27984dd079d2fe617089fa97eb048c226843c97b72a6c2ba84c097ab071c3754b7d8a6609325a6ccbb16e9208e043882290df14cc0db43b187ae0cf41d846e190de217c42e42218dc2088447046eb866a1baa18ecbd311c626d44dc831d11152cee0e281c3164313044b080311641226e32c889a8ac7238c1e88562967330cc2754b2981ce00dc0634b05918a3712156c8e307ae0ab255cc64b167928be6918a2f12290e266918389072a2392544c8e305562a22554c1590f592a56475852f13311b161c48911013a14443624a8985b20c2a2f7cadd0d0a2542251c2b5052e17ba24bc497094623c2528c7f5177522364618695162e223251ac27d0232206c33641ef8222040c0f7402b805600ec0c04a2f87222392511c64910f22172502c86908d6210a501c64510b91f0e3248b0c87331f0c1cc44958a3e125469449b7873a030a4dac9b5136e25345ed43a98a020ea24acc8e505162562500c8e30fea1d042a049f3910e336a3c3c58f0f0d261e14e842492e3105c20e81848e531ca447240e98b8e03a4154880481c7039404880e292b3008c00e8d3511c908ae1158b5892a32b9457c494791ca1514624420f841e238249dc0731449244e38b8a2e87c314641f0827d0982046422e490f80fa25e2486c0210046007426e8e3e92130b6c4d848a591be0f546434859855e10f2418c87f10a9135e473850107d2135a40bc87f10a120264048b3e8f9b1c7c2db897a8f8f2ce45a644cf91ce0cf426e833b099d1e5602c8bde8e53239c280833509a11c5638a872911e5184630a86108f0b238c5e889011ae919ee47381d30cf51e0e5778af10d121a34479475590fe32d23a8c3911876369239ec119121a38a2386c70d0df91cee19a8afc8e230cc471d46fb8d46228237cc09319711bd6430885c8ddf2aa468f46eb8a0231ca114c22911cd046e37f811a851f0aac147457f8afe1d52081c103026a061236fc97d11cd0ab647182ad19f119ee47385030f0519be34f8bf485130a2c144465f88ca2fe22f7c8d90bdd18b64718bd30a8626e2311c7db130e1f62309c9050f9e244a214c42911cd182608b805c8437045410d45ef90ee214225cc5110971178647285fd1275176e45488b70be515ee4718589160914f63a089c0872f0e5c29e454b866a10020c1c86703050b5626e82d48a7f13cc26e897089db31b462e434585260d1225fc8e506620852146c28d1a7112d6676862d00ca251a239c4f31571046e38885688213042408d442d91c613e419682a70f4503a6074845308ae2f82174cd0705d1103604e809b11be1c6c2e985e8880b2bc45778b41168628d4377854a845b08cc2028233045a1e42202c791045e13e2200c8e509ba2d4a1afc4f913f200dc0c0430586be14fc182850a87ff15ec0c043fd825a25121deca6318650e9e47284f305362a120e6c1cd13510e8e1d187e512dd073651a81cc86df2c6c3ed436d91ba006400e80371406349a1b0c3c509d90d76408815f05df00843fe42ed8cbe2392173c8df0ff223a2172c4a507f6213216ac5010bc108a62808784840b1b341b686c483f3237c2e987f506bd07b646f858906dd079e0938660839b245c37588e10006256427c418d91c625d430b87cd0e7500ce0198b20830718fc429417791be16dc3f887190ba617ba0aac7af0f6209bc429410b8c7221e442c4107850209fc48f81cc81ff0bb447140c982ae1eb203ac8e507722ea202bc2670e2e093a02ac1db1a59009e2eb802700ae239c02a88e1118a1be468b405580ae239c02a8027085a1be437d815900ea238c2e985d50f4e1fb446f88dd078e03fc28780c9024a25c4043896919e606ec2f288150ffa334463385230a5219bc25f80e90232389c0bb8be114fe12dc09681e681ff12241f388110ffa00840af8a0a819310a447340758ba623741f3802700ae239c46f80750f4e0924294852304c633f402a84a5085a1be40648bf70a1e25c409284f3195e02946c681ed037a07e43cf40c9894a37e42878aae80eb05644b4405780ae253c2e988de80af175c2ea805711c2009c37c86fb11ba032407f86fb0df2238402b88dd019214bc46e85d311be056402b88610df2009c2e78c5700021cc454b825700ea237403e80130196366c4f0407580ea)) (q (ReplayFast.packedGroup 6 0x20be4ce807e905321dc64b47718ee21f6a186c8e305620f6c18648238fca0ee43ee48198c9a11e4428477f90d221520aec4c102ba2dc23b6c8690912210a396cd7117222b7a394cb3509fb1f3c06944f589fa13d447841df91ba03940ef438d8bfa0cc41c646ff891235e237bc4a715d502be43b80ae8de7174c1dc87e518fd1aee47184a5105103e607c88dc8d371d0c58c80768d072f14556467391ce356c4ad463589d6236467b45ef905e20cc3b645dd91be09a468845d9866a1cb22ccc4f3115e1ca22bac81b09f20aa421f456d91be0f546c745439886239229cc1dd176914360b28af689db2f1c2cc43a787860e9a24cc3370bb9116e16d87da826704e409942fd90ea3392168ca0f11cd087e0d6845a843714341ef41f9891201720e8c54313a9059e2268166837f163c2f78aca82cf048c21d410f8562143c1ed82fc82132b7434d40a59ae22b7c4a68bd6813313b4541407f80661302012c8e501320924121802502ce029403f8aec814b026429789270492009446f83db013602941fa810911ce237465582a5021e1cf4505410f8132249c12483f50212009446f809b0a5e043c46e8cab0532381c5fb8dac821f1dfc5f340a5804a0264121856d00a6334c0b383f30a5e239c124892700f21bcc37b81bf0982255429c812d10f219ca012c025013209244938575184a2372012c8dd0132092408782df0cce13bc10d80a5054a00146f185d3124e148c29480791046381c5b88087125e086401282a505be174c255804f03522a4c54f40258e3618d410f8053009a00942ec868303c607e40e8808709322da405f41d183a2307210fc2df0a4614a40f187d70fea2a4c4a58499043d0746190821e821f237404c852f11ce249c1098b708133378c03c89690132073c49881d103a6239c4728aed02ce174c087416791be01342b6410f93b61a643248bab0dc21bfc38288f2813323944b4897913be0fd4087864902ce01e443c8539025a1464168869908fe026401388df136637bc35d881893bf239403f8aec92f3277c4b4897905a1277e0b48b7111b925e6008800d1bc2084c46f496991ba06ec1b988e4813305644b4407f81320cdc03f407991ba01e4472466782d2010a03cc66705620f9c5ed8079103612944ef83f3133a2ed40218aec8ccf12941f389df12c223744ce88e488ff074c63540798126006425283e713be143c1588bf511ca0fcc2fe866711ca0f9c28783f3012612944ef80790982258426b8a1309122ed423f83a311ba020c5bc466791be0f6c71c8337098201346a388dc80f3024c4728079066e07444bc43f18a5e0fc423f43118d96199c1884a2f945e057a168c8e703820b42156c8dd0772205200ac8e3002e005454e82ac95f7239427783330526312467f85fc8cd7237c073866a92570cc4472458f8b1e2be457d892b0f0d042e433810a98af1f3c5924c43877227da61fc1a515f130f635f86de98570f4400e82a50e211f7e3f587e10fbd1d4e47b875311410c8647182a506412fbe2778cee97bb23941988b5297b7129421f4bc991c625847244b598a020ac46b1482985620f6c414421f843e37625a5c97d123920a647189611052130233dc8e70a5e19ea59bc3dd0fda0ea2593c7ed0f521f5a592cb2b11112c8e1ee83d50fad2c462538dd6961f238459687cf166a2d222bdc8df0ba615ea2a3c54715f22bec4958d988d371f145728afb0bde2b2c6cc43e18d360f820adc7c502b52b7e5f78b0e956b2fbc58849bb97de26ea4dacbc917b9222e44589b4955b222c5ee4431969610c2521cb4b16b115be2b78b24941b15bc593400b8ade002a2aac555164925f62aa8b26919f1554005474d941a2c8a2c7c58f119d1b162c7874c8a8f151c467460b8cfe182a309c9150d890d7e0a5835e8ae315c43094751990a2f6a349c97d11cd0ec6349860a850314c41d8427985021d42083c279020d172e2e58a42811315c40444a8985762cda517c48919e90e263d3838890df0b6c437493b85b6360a39ec7a7145d183e307873c91670cc449d46f98f4e1be2435ce2f11cd0b5619a82d48d2f388c46e43df84da0f7a1fcc8b310d501561fc805485a31a5c473403385a200ca2cbc2bb0b2d28d619b8e1c94271e9c65c41058292041224ac2b519590bd617a88e687830f0424a457b8af6237a479c5d30d3217dc47989db1c1123ce479899b8fc21f6a49bc8e310fe326a46dc639112b219c42948178c92205a420c8e1165a1f3c4d647c58a8e1d323aec12b19d51d0e4708b2b122e1f1a399c7030d1e244c3ae8c0d0d46230c02088a28c87237c52e80ed02b50a3e199828e8c431c5c3e245918d4206122b2c6430e3618822a7c54f03190416093810485f331b44df89a505f224da238c4b108e2215229ec8dd13d6030a22ec45d1ba913863a18c5689b336b46ea40418082174c46f43cb810e30f2020c041136109d608681490b2237cc0c241cb87d2203a0d4c4d911c9010646e88e519b61a8c2e985d50bae0f2c0208c570c3a072c0d48c430e2e221c3238d9f11b6046402980df04ea385226cc39118a9072e0208c570a320f2c47181cb00a212ac5448e00839701046898cdb079617542b240418ba60f2c47280410a02000419a872d11c6356c0e5804d15bd010629788e50f5e000404384e1066a284c4cd853d0e66312461683f10772) (ReplayFast.packedGroup 6 0x30426a873311c1030600288dd02ca03044728dbf0dfe1354036869904861b84470871911ca0fcc59d88408dc3238c3a487f5153e1df45a985111389090e002816511ba36fc37f806d11ca17141cd40e387b6014407140c189aa23844618809000a090c0b288dd1b7e1bfc036848911ca1a6406087190af21d4c32489db066a16342008d4d0dc20d343a4870514f6238c36689d50e4d030626a88e1118600140b288dd0dfe01b447286990b8a0302121c829000a1354124816511ba1bfc4728dbf11c201b434c82430e32210447187f50e922a7c3be8b530a222712121c829000a05942448249020a135412188dd1b7e1bfc03688e50d32237c51a85c506be20b40af8299055214442788bcf08f63022420c105094e0fcc590833713222ba404e8aaf15d6144471a4829800a13544708809105214bc03685790ea71a643248dc313b6046c37088ad0ea520a626a88e111860014297816511ba1bfc4728dbf00da122434c8e210b8b237c6a585c50d2d2026002848911ca0594299833111ba1bfc1dc8ac11b7e01d403e8bf916da0b8c64c47eb91d60b5226ac4d500091ef61988073163d115e07984571a491dee34c88d912561b843a9475d801621023a4c7e507721ad232fcbc111c62f444808d968c0323942788b6316a517ce5e287848917122c5ec43f5979e126450583f51b5917163f28e168b1b239419a84dd03522b1a2bcc7eb0fc21f6a1dac41308161ef2166c3d1059a0ed219cc021003e006419c88dc896712345f0445f8c921d221fbc8650b190c765e888e31af621aa002c00509ae2392186c093072a312a0c1c09d171500164d881830eba00120ebca0707ee075c4fe8e4c83cf14c44a641e38bea17141ee8d768307238c50b4005800a060a0bec3ed03cd02663248d94800b26c400288dd0d32052c324817c800b117c46e84af0132237c2e9814b1b7e2394186892b11c217cc34c80050966353408d88530bfa1c1442f8625138a03040f188e5066a197a0f1c8a115fa23dc3fb8ab6818323944e2814b1b7e38fc5638afd0351001646e88e5029636fc46f85d311c21c6415886990c9e194432c8e0d147e078c5e68ceb017604b40908127013a2e142bc8ac716a617b400284990c0200c4060430d91ca1a644578bb30c9e19446f78659179a152a04cc0990ba624ac470845f095e237402883db04d2038c0a58dbf1036202447286990c9212cc6a6811b10a62b1c382885f0c4a2bf44e281a881332374470845f142e12bc02883db04d2038c0a58dbf103620243bd8c6d061a23943d58c01122e2cac5658557119e26b4525858f12fa1d0c5e0842301da30bc5e98c0f14ba29f43a6809d166a2d2418e87c90f3a26f44d280990e2e19245518c35096636d44b9480987d2213204cc72b192a32fc3bd80988f9704b43094643979e1f2a251c9fb0981117e471845f10ee25dc470845f11c6128c46e814b11861a6432144a38946300a321c8e5066a010446a89c51af236fc5a983b913d620a45c78a0e89473904251864f0cb1117e47086431422239447188e10c8623740a587190be636fc22f83310ba61fd42a185a31436333c14980fd09822a5c48d445f90e21a646ff8a751b9e046c42984b308be2022357c6af0d95292659a874d156a24f2321c6430c5e238a321c64311be237447283310a86168c4428a1b150d190e47287ab181e2f4447089171656292c36288cf135a23743218a5d187e25f43a18a491782108c4718901137230043ce89bd11be03b4565874d166a2d243e48d71182e309c6178c350b4a325439582690cd6360c6368c5d150632fc1f484dd038e041451a811715f62e243248831098238140558b311575292617688dc87ff239401e83fe94132824515499b858a19c46ae417d91ca0ee41988ac11b7e206c42988691af22afc5a98075055212e403e8b97100a00c4207817c82371a6408d492b8fd6266a404c8e5179e373c37987e116a618944e2465f91ca17f42e9850107d213742008a2f0de6202455b44b39af221a432f84b315a908865a18221168119c6011802103a10af615e82bf0c610b1616282c70c61152e47283e918b2152a2f9c6630ce221420dec5f307ce14440de486b920235c2401caad11ce2fdc3d787b111b219c437a477d87ce2b046c4468b8d161624471468b91c22b7c34588dd11be2ab43bd877d1256237c46e8803134d1a2e56f8aad11c2237c46e868b0ef5200e52488e48ef7386c473886b05620f6c457869917ee1ebc3d888e51a3e236405d8bb3012e173c5e4812716991a2e56f8aad11c2239c3bd880311ce2fdc3d7868a8853239c34c842895bf2ab456f486b91ce230c4354adf91ce23844718bf70f5e1ec434545a991ca30043d585a887f31f8c1fc4adb866a17f4625459d8dae1672556c1c715592ad64f7829e8623238434785af0dae0c42556cd8311ca0cd42808c64952717545934a4985b6328a507c6590fb125361f4894c831b2384461818c93bf04f42a249d5825a01524d1c9a3180926d65728c3e8c2f23844658616936729ec203497983a627c2394cb2d0e5223824b4c93d161d256e16d852d149107de0fb8d80929b0cf426e8ada92972fa455a4931815a1d2a479cdd3155d21d64578b5e8e5b35ec39640a5978a0292394c93d0e5120ce49e8d928ebb143c3ae43f787ee0d12052c9b50149))))) (q (q (q (ReplayFast.packedGroup 6 0x5447288e3000a1fb43d383c709de001434c88e30a5a12c41ae8649085114b63d387ed0b32206c296856a8b33007c01083391c7915ae1ae88690c9220c2296c14309e2238428888fa88ab01b400a88e5121a115400c801b158d115600280e30f4e237c47187ed002a239426e83c708aa0d744348b3288ab1e9c47187ed11ca24341e38ad50ff90dfe4fc845509f1056e6fc8489029e243426e852d02b62bda071c4d711c901b62cc821300da038c13088df00a20f6c04d80d881c71664071873311c1038e46f806d04d2038c46f82690cd61674002806d11be014413483e706fe0ed21e4cad516a501b600285990b3a1e9c47187ed0ad601b41e4853311ca22cc46f43c98fae0104349406d8b3a238c2cc80050f4e1fb41f3856b079201b43eb43c9894e0f222b5c599000a1a6447088c51a2e16740368599000a238c687856a8b3b18fc44a437f91be0f6c1bf80d8834b06944a8408f834a023a2ccc4d711c915fe4e5857e8adb0c242b645958e5614fa29acc710a690f2656a83c884472f04111456d938e30d426f89d10aba32342b6457f89be32342ca856d916212a229fcc5d139114d662e8c808a3b305c61444ff919e26b2005c00b135913ee467893489c3002c49a44df997e273226accbf0f6512a665f89a088231f5c20887d880ff18a403f427b84f62b4224fc63311c9078e4c181e2843b006c10e4301801e0c02249cc3d11cd122e44688e6890b15fc47144578d2a21d2229c59d11c110a6244877e877b18e47184285804630aa13cc28504f10ade15b82bb0779041e13d8106883f0adc54443858a460e1220dc51d09150b2e16f8666843f123410f428f85960a3a02ac15300a900ce0068032863b1cb418e44158b1e1d320a4ca07006e36fc1dc81490b810cfe4728a1d0a7e0cfc1b14095867e02521fac3dd198d0be665f8c9505f2197c14d8493060d0f7e57484c0808b237c073804501c10f2646f809b09f615b20e0c1c109be353a1dac4af11e50a0614c83b483ef07dc62a41bd91ca0ee4560415b89120ee419c85c704ea31cc4f4408f82b62be200ac08f000a10a40de8015000a1fc41e4808f11ca0ee421485b712760a04401883e837b28ec4704015811e0f2450380050852237c0de80150a622d9a0dec1bd102d0f260de881711c50b9e470858905cd0e86628864f0ca21afa18ccbc10be5085647187f90cd106f60de8429000906f60478709037902be05788e2837b023c00281bd0a5a10a20dec8e1011e001447281bd0632237c401821486330b6c4418e1a837b06f447188df0ba60014470880305cd06f60de88e1000a386c04788e5067a0ee451241bd811e0b8417188e511c2001434788750ce503de47088cb0c2e03da047c08f1b0503fe470868f1365023e3e180050632023c5a7824311cd023e18c82430632237c13880ff00a204ac253800511ce1a6445787a7037a2c4404783db01b10c6600288e11c362ab214ac7ed0e7e1e2207fc00511c60a542ea80ff13110a5647180050ad6239c121800511c615ac47387ed0fae23846d5868f0e2e14bc3458b0b0f6a3502146c3190529092622b845301e5090e297897884472f143c28c04842b1fc410a40ff8c8e198c33280fe8437175c63784e0842b237c2e988e8820b073c1f68a2681d3076c08240c180622c1a002c00507ce030203fc28f00fd030647280c1000a03a401288e312cd03a6074800501821664470868f11ba347c321821b0912129c56a81650562201420d8421083e085210dc96711c5085663a8d3481d31f0c060c0c100da0012060c0050182009447180e911ba086c10a8005094e2b54060850f11ba03a426a82131b15086e3fa88e50e922a7c5604215800a030401288e31a92237426a80050182009447180e90fea23943a48a9f158211fc111871d0d32059437f848906be08542718a0b0f621ebc10d89f109120e140b287bd00e60f4c1e4828d0d4236a454d421b995e086a111c223000a129c56a80c10a1e14cc46e802511c603a43fa84d502ca1f5c35a8bcf0fca084c3be42238182001426a852f01d20094471871d0a661fd43eb8caf14a21ebc10dc64902361dea074c8e5000a030446f821b04c2026c46e80dd0cd6090c07488dd0486030426a8249044503a61c280e8843712a410d4385890a13a41e2853484930014060802511c63522111c0050d32237c0b2899d04c2026c06e866b0dfe12244f888270bfa073c2e28ac70446381c5e784e304920e840cf86a10f220f7a124c18100621304150850f0709090e12188dd000a030446f82610cd6026c06e85290a4603a40128d4911c5090e46e80050182237c130809b01ba14a429184d50d3209244ce81650dfe122451385c5158e0a641118bcf1bca138c35081810062130423d828c84470a6446f8a0b164606a44ae83f481d313ec287812b09fe127c04183950445030600282430182238426a86990e06174c2ea85d70c161c0c2e988dd11be135434c80c1000a090c134866b01d22f3c6068415025a18ea20ac4a711ca198437b8417082a029c4b640e991ca12142538ad511be09a433585fd141628fc1ef882d01d2352c0418091194a0e743a58a850932105c0be460b8e4e1ebc3054727894e2b5446e88df04d219ac47288dd11be282c2638d4b073a1a5a381c0c10e06135434c891311c11b864f28b528487) (q (ReplayFast.packedGroup 6 0x239a036c4a90ab90146002809f00a212ec28f85270116036c0a58a450256239419a814b00da251c140840b0289027e002814b0d01022e04f88e310ee036c028808b11ca0cd40a5852f0976324c6df81a91af2321c27c814588260d343138ca6811700140a5868080db36fc4728335094212340d18d79029228ac2008c87096e00fc3f2829d06561daa028c00500da14c4405826111ca052c26b81d500a101b6002880b04c223940a289250392076c0ee808b00a323840a282b1095e2394280809f066a036c0a580511b7e137426b88c3028e16342fe860116a21ebc0368b3f156d051e090844d08890516471809f11ca0144002880b04ce098447088770fea2a3c26b86950319027e1f48145013e12f40a384af109a3164280882b000a24cc06d814b04aa062c0a4cdbf12e2321a04fc1451266140404f88e4828f00140a58a45028a147c29388e5028e37dc610414780a2140440282b31b090516002814b028a051c264824c828f23940e386ea828b239428086dc8257239419a814b07820ffc175848f128d03de24280f71b45041616f816281ef153c47040b9962e32a458d80b881d31c943fb82fc81c7147c26d84d281bf23942a28b6906d1036e4728501038e176446d40b98b0a1b9a057c417190d022e54e81b680df3254458406d91c22c6c666861d12f501ae2e887d680a3001440688de808b00fc3b24015934a15b2002c015000a01bc1f48050802b01bc0028051002a090c0224015800a01ac3f885d311ca01bc02884dd193a0054036801511ca00140378051193a0ee40a6406d872a2ada00ac01500da2394002806f00a213740358c9d01b6022c69787a90f4a23644298869029635e41af408b91ca00140378051015e075c022406b808a25fc057405191ce1a6441d404580de00146c8806b00da02bc47280150912237c2e7806f008a238400287a71806010402880e9179a0064177406b80de26c2022c06d015e237c00a88e701c612242e7804500a3239426e802101b609d42df404591ce005403680af01c623940a78489000a01bc47088cb11be0144188841b0dfe137434785c701ee175c2ea804500320bbc035814f0912006417783bf01060f8c4db87a518de18d428c811908ba19b40c2842501161a841ab823b017101ae06f806b01160d041a784d881ef01b446f88e7015e038c4ad88e5000a188c3f280e900320bba022c06f000a2384465868f00da13e44fc8003006e305431a87a50e5e011411b850a81d3053c37f848906bd01ae47088cb0ac2037c133809d00d625ec14e861d0435038e47280af11ce1374071806d029635e4434864910a5038e071801d0532321a071c8df00a201bc00285c7159a02743e040db91ca0a640fb40af80de00145d2806f000a238c3a387ed10ee2614057805311ca005446f80e30d32235441d8811121a171c070827101b5038e46f80e300de001405788e701ee239400a806d1bf212240a784a7121a238c3a387ed10ee261407480270a5e0d7c1f88771193a05143bc40f780da239400a815a81c701bc00288e301c6005447288e709ba237c03683b9029636fc2b540e39c3e238c5498877192e1fb432888d918de167c42d40db91c21a3c037800504ce03da037c06d11ca001403785d301b60f9c1f4895707da0fac47387a70d3217c417a81bd115a14440958147095e10ec5a787df054e2d8c5038105029213e44fc833f0226102c0c281511032046c0718852828f036c1f388e3142d038e21b867881b7036c4af80e2820b23942e1814c81c72394037806d01b6001407187a716c612bc0de81770a95038e06d80e312be2382071c06d002a2394473890d09ba036c002806f0ba61a3c38c85b70296038c64e862309a21f9428286db028e053455f40e391ce281c29884ce81b701b406d80190036007456340db800a01bc06d87a701c606f44718a750fe223941e3810503ce206c28788050566346a0f3c8e5010605345bc85c2829b053447241bd91c22e7a071c06d02ee239403780db000a1e9c4718a7503ce038a0bbc14b1b7d038e472833d002a137406d8699000a01bc47088c50e3216dc36581bd0db6051c49640db91c6239403786f311ce036c26e800501c6238c037899f0f2624da071c0e311c2140c64e84d081c728b40bb40db91c6036c47280151bf2239403786f3002a239c48687fd01c5036e06d80e311c5053604189310185038e472806f11ce137400285d3193a0b9c28184d081b7238c47288e709ba239403786f3002a15aa037c00511be01bc1f4895711ce1e9c5cf82f511c2144409580db095e330421d82a713f2052c71940db80de0f9c50b88e280df115446f806f07b6237c07380da80df239422a88df00a2038c34c80050f4e05341e283bf10460e743f387ef04d2001407187a7002a1a644728a0b11be115402884af06fe0394660806f120e238412f8273013a08044628c4f14da0d0c22088ad14f614ec27a437f8c9228ba134cd17173e144447087a10769053622a80e30d3200143d388df11ca005417783b50a2213c40a6826885df007c177426980a212bc496802304d20dfa0a6c35d123205bc34b88ff103601f4213814c88ab038c46f88e511c61154296859d0b8914b647288df0b3a038c29688de8b8b237c00287a70fda005447283c70d3212241ae84f30be116760738d268a5b) (ReplayFast.packedGroup 6 0x83e1ed820f070d04a628782df12c204a45a6428f91ce1a5445786911bdd0a063ed8de9167d09f647385e70c862c0a13ac3370d9d09ce47388af079d09c6565855e84d70edc56742698d32238438b8ae084c322bc1d08bb284bf23842d786d70685090e60787ab0b6508ee586864b19c508de4e9878e832f1eac60c41918322065a044c8ef14ce022208fc8e104c206ec08f421b960a238202dc05b1455080647084eb0d3e186420341f78296061a0f7c8e3095e013c16e856283cf013c54b408591ca0cc42778085097e13e20aac86702a9075e02184a283ab12c46748cd4837f19343248d72837b01c43cf41a387e61faa0c7c88515d9063643488428317192442f887310a905f65a48c57086105de431858a829f237c1318552829b31b4395814c81132c6456e88ef1b7202220a2c15909de12240f78144828f13bc4c7414582b2045c3048c7b0735041643f88630d8503de4718c9f11bd03a6389867c80ff1b140df4075828a13e2028c8e70f5e227200ac8e70f4e1af2002c005002a09840a586028067130424c8b9c803b156c4a4401580a2238400e801511ce2394019807501061a544618afd114213cc1ca8c5318920a7403f8ac1078a0efc00281a9003e053c04f88ad029612bc158814707ce03a40cf81a301ee2a3429486a109ee356413d40e991c203a451584cb0c3e1c7c082414791c2014400e88e711860bd43d787b1190504162ac86cc81ef09ac534818b15a501fe433863d091501d602888e7003a238434a88c315fa228427981a9029601d466b801c80eb2b1c3b68d788067005402888e7003a238447288c305ea1ebc3d8869515fa228427981a9029600f41e183a7141201f40198a7912aa1454245401d802a239400e801f0042053c02888e701ee0fcc03f8015056212bc07b83e713c623941c28489003a006400f808300ea00840a7839500a2239c4708695029614442848a3f1a3e12e466487af074e31246298ac1053a0efc3508105053a0f9c244814b00a2239c433863d1aae19640c48605083a0ff2082c971145606140be89450062355c08c8aed025a212c13e808d13560dba03fcceb024e01fc590808d142503de02888e1003a007c06d80150042053c15888e70d2a041402888e1003a007c47280db002a00840a78395056212bc4f180f7002a0ac425789e311c2239400e801901060e5402888e70d2a052c2888509147e12e466487b10f5e0f246248c5314f20f141df829d0d4225c45158abb1aad03de6758805024e111c03f8bcf15820e2c4c58d59078a0efc1ec86a101ee29b2082c8e5072a052c02888e707da01fc5e787b10f5e2b0453c83c5077e041427b850909721a84624840b08260612082c98b142a27840188a1c81ef29a4003407f91ca020c5b180b91581007600a814700fe14446758121024e2394158805111ce238434a814b003a201c16483e7063e03dc1f3839105622f3c3d887af1c0e2c0c53c84e309d2102420783d90b2103de50581a9093200c446d818f145501fe00a81470a2233ac0908127025a239407b82b100a2239c4708695029613e455f80370c0a053c02888e711b618dc0828aed0cb2126403f4147802a239402888e711c21a540a582f5138a1ec43d78e0713f205dc00d81210dee051a0bbcabf029e18dc1d84147822616ec42140f780a2036c47040b996f2126203fcb6300fa2b1200ac8e311c2005402888e711861a540a588e511420bd457e84f311aa1ec43d7807f1b7e35e42fe8c4905260634641407f90ce051a00ac051180223944708917165603dc565855709fe31e403f8bd111c600145aa872b120227ec0bb8bc10dda26e43ce80b9185e005447188e100a2239c34a82d110c21ec43d78d36802b31b400a805111c2036a00ac58f12fa1d0c5ae865f002a32540c6c5a3029636fc37f8b710736057454b8499011a265a05cc07f11c6014447388e10172036c0344177924603de47183bc817314cc5b6407f91c6014447388e10d2a00140a5807f118621dc45082f509e623543d887af1c0e03dc02888e711860bd43d787b110ee00144bb814704de11ec32b8b870172237a07bcd7906be1484641847b170e237c3fa80f680ff01fc23d88e300a2239c47080db00d1005660787ab0029056e47388c50d7e0bd203fc05111c200145c3807f11c6036c60788e50f560bb46008b5514b61f140ad8acb0a8e25f43a18b5d0cbe0c2448b8b2b09fe2f043768bd1120226e43ce89bd185e30d42d28a4b18f2052c39589c702ee01444708005170e237c03f88e711c6294434a82d110c21ebc69b417798da0be44e8846b0dfe323426a855d0952225c56b8c7115b2304c602831918ee105422880f282b70ef4471407f91c6014447388e100fe01a4002814b05c60b846704151881e2f7203fc05101b500e60438ac28067014447387b10f5e09bc5e788e500660f0c14d807f059e121c01c815111c225fc4ce8d1d0aee160c2e886e680ff014447388e500fe146466c865880730c6c01c415191ca239c34a88c3109e2714370414f91be171c2ee414d98e2323456b84d5112e12a42ae4149992a15fa0a3c48b10ee190442e40db91ce231406d414585520b2206dc0db11cd04ae45e88d281b71e9c17a407f80a2239c3a788e3051e01fc417807d11c20e9c34a8b80813f239c3d386de802b26f400a408b9612))) (q (q (ReplayFast.packedGroup 6 0x76e0ed85110176077404b80cd143a00c44f041dd91c2236c5658c010d2a30bc05d809111c21c7c3958add122e2cac00586ed0f56303c1cf807f082a1e1c40d869b17e22d74229888b180e376c6a889a501a60a0c03641db91c2236c5658c010e3e1a5456e89171656002c37687ab181e30bc52a807f082a1e1c34d8b5d1116376c4d2806d186a0cfc05280d31aa2021c2438c06834703e400184a100060f6c07c83f307ce37e42e78489094e06065fd839f090903e600183db11c2218434881811b061a5445780f90562190c2528d1f0176025c0d180511bde115428a8d370682124c5b9879508f611f4195824c8303000c0c08548834712941ed852f05ca0fec62c8bdf0596068a0c0c8e70a020cd4158891116b214bc1fd88cd099a0d6c0ed834b1ba9000e5aa88e111be000c34881dd1b061a5445786431a3e03e405780511bde115458d8b450a2a18dc01f8181092610642108bac83bb2d5400185491872239a0c0c15908ea119465d8bad0302093403e8e2700ce1f945d887da81f31a4411d40039782001456e88e1122e2cac00586ed14b60fb4084869b16ba222c46f87ab181e30bc63684d70e5630046ed89a5000603e463c81dd000a237c26b800301f2238434a8add14b60fb4084869b16ba1c7c48b8b2b17820f9c247831107ce00145e082b109ae37e425280f918f231b461787ab15ba238448b8b2b00161bb41f681090d362d744458c0f1802376c4d286950e3e1a141288207053e2e8c5e987c91ae20cfc61a89d1054e2b646098d531592034c6a88a4b11310c465258add14b62b2c6cc83e71bf2122463c8c6d185e1eac00586ed1116303c46f84d71802376c4d281090586034c052833f186a27441538ad9182610044d48d9d08a200fc0798ab9120a2a2c33b86311aa62b245e9887f14a2345437441dd80da30d419f80a501a6236c5658d9914960b0a07cc8e10d2a21e4461848b0d4e2e0417a83110d661ebc5e58b38800731b461787ab1782001456e88e1122e2cac00586ed14b60fb4084869b16ba222c60788df1802376c4d2872b066a14041f484dd035203e41f48501066a238426b869505621c7c30f8ddd0a9a1a9c3b6809d16a2204405d8393071e17f41ec800319be12dc00e87af0e5d03e663c89c7015e292c46d8acb1b320b0c06980a5067e30d44e883e3078215741e38c8b157a2b646098401038e2f5408b85270a3e2e246ac81af162a29c407980f9093a3162057c4dd07d2140419a82b10a5e0b9425283f317d62dcc3f581dd0a720cac1f88043015d12de01b8159070a318451544a994ba042456e8df105f10d0665d8d1f068228d2253c083090d0be617c8b771aa10da61f383db056212945b98369017512861f38df907e612241c283db0b9e0e7c5fd827515da3264086869717fe19b41df8aa0891f114c2478a54890f0394193853d1bd10b0e2438a8b1aa10afe46f87f51b4d07960f2862715010a1e16382c3057e1c7c1434493894a23f2227c1c71331094625288e10e3e081c3188db514aa14445b9420791c2293c3088511089e110a009c2511c8a081c0094249981e1eac42241cd9aa6073420040f994de349412480f909ce08cc1c9851a81bf021c4a384e701bd0dfe47387a706fd123e2888ce685070294141448b91c21c7c5cd448794b6151c52488de890b09d464c446b8fca2e1222ecdd10981095e0ac825686231914325831088ab239c14b869d1bdd11160488388886f29ec3898b9a83c724a40f1443191761efa14dc8e7115e0a6c212c8e70cfe37ba20dc56f09c1105e50684e0882b069450643ed87da2832205c83309fa2c945214409965a23843e784fe880f269461a806c841f23840e983350a0e083a0e0c117038110163d787b11905100627689a280db274429f806c87871fcc463406d87860f8c036406f9aa62694609851d186a2b6429a85950786157425483e300de322441c8abc87fb0f8c1fe41cd8ce20b140e643ff84ce1c6c12843019192156a047c6c5011e25f448e8b2d0aa20be44b48405169108de61a823713a22af464589cb00de0c021dac7ab07690ff61e08c8b078e1572180c3c707821572143ca6b0a1618543684283867e30d20eac87903a909ee143828304f5005e00b81530601069636281a500fd0fb608487c5136901be647806e87c7323403743c998e2275a1e3cc950ee50f0e64a84de8783325438543b797da26f21dac9bb137d0ec620a8902875324f448143a792ca1b04622886913d9083e10788e0874300642cc421d80460872083c527020d0636244818c81c7038c47342ef80320bba135c52504d5073e0e78d6482571fec0954279872a09e2083c26d020d0e7643e8720871b140459b83a90bfa0f6c62685408453361c1c641b98a5e08a20d9caef15e206cc0dc43878bb6239a1bfc8e7118a1a54451408f811e01fa1b7c01f0036048437b436981222aba030cc850085016e030805a86bf0274661435789120f9c5bf434d82262b8a1a0c06701750cae16f832b12c10cfe60787ab06110cf6133825d0a8a184a195c0b316990c6e60785a8863335c40528671058a19dc39443119136239a17ec8e719b2230c4a486450cb20bd217cc41516690bae4a486450c96124a173c2fb00e90b4646f83d70562143c0a7809b02ce0e32164c48d0a890a9e63c872b138e053214dc6451565) (ReplayFast.packedGroup 6 0x237c131809b01ba208407c83e71bf200bc013839f17f600cc0188ca113c201d45898cb1153d00be1f383850136098c0ac850f133a2b9c5ca852908f611bc4fd8751005e16e40fa896d0ae903e643f8861115e259c5018687172a192c0e48dee81ab01e40014099813206e404c80030a1e31e44ce8bc1185e001456e810f11be296c38f810907da105c26b8d830d2a31b4600872b149603e456581cf1b3205340b78069020e360c07c81cf02de2674287814d03a6137406a8e3f05aa068c5aa40d595ba043c52d8109082e1bb46c18a4b0e56300463683ed0a1e31e43d58c0f185e0cd426e8e47061a06a40e880f3035e22641d48b5d1116376c4d289c701aa2b2c68080a5067e03a2083c10716aa19240c585d30ad2046c2bc87050c4a242c47b88a0820f1bb45e987ab181e07443168ddb134a01b461a833f1ae21f245ae83a9020e0ec20dcc8e309ae01a20d1cd270496016a0b7c10f11be143c37c8b6301250536648811303b62872049c50f133a024c041839516f200ca083ca4d180d03e631c886710a503a661a89d107c60f042ae83c719162af456c8c131aa62b245e9806881ab18e443388528133000c287899d000a0354471887f01d219244b38af5081a36dc0e7838507ce12240ac8027073e37e404c8bfb006600c46508c1113c237f42638b31027e03ac15484e301f103a606a80030a1e1ffc46f8d8505662aa4237847501d210e207cc497087d03a610181ff1729035603c8002815f239c1fd867a8007000c05788e300d2135a057c8e101aa187c00188e3015e03a4324871709ae230c1348b9b144633ec10285810db21b4c1fb40e9800a000c06a88e1015e03e447183c3020e135c1f38ddd118633244e281591bf212240d480e9020e0f9c00280d51bf223840578003029a03e2074c3cf0bee22b41cf8bfb1bfa2d4c4968c49007e1f944b6829d0db61dac0748b9a820f238406a8c3904e503e6471887f11c2237c38f89750b1228042f48b7a81ab001400188e310fe24045e88add11c2245c595800b0f56303c5e08c2f18f203e43248a4b1b6e01fc20a80ed0d36108c4dc80d50006238c07c896681ab31b40b783e714ba12a45a487c9076e269457a8acb1bf2122460080d5066a140440f85d9047e0e7c083838c81ab05641cf865f067e30d44e882a715b2304c6a98ac911de2414545888512420e6c18380d502ba148414e87e50bc60e9a083c5c71a7903e6083800511c22cac0018b5501f203b45e88bc115ba238c20a874316ba1f2461c816f18da30bc3d58c0f1202245c00586ed13720edc4d28c79149612a40698ac912960cfc61a89d1054e2b646098c011aa505be1f388e1015e000c471871f1b0a24dc3fa82b310921e4c5208df90a220e7c5fd807512222f3c1d0414d903e171c2808bfb13c237440188a94820f000c47188e110fe1bd43258c39051d03e600188e312022f445e0800515ba238448b8b2b00162d5437689b9015e31e43d58c0f185e296c08483ed14961a6c5ae87c9076e03e443088e10006238c46f871f0bd234dc61c805081f331b439589a51746271c6008acb0cbe1e1c19f82c3186a034c4e88ac91aa6304c56c8c39029902be0e4869511ce0cd40dc400380061924057887910a2000c32480af161a238434784d707ce335c461865b0eda33244e2809d004e05646fc81dd06da17f426388df13562ada057cbc1000a2b7447089171656002c0018a4b082a01fc34d84230f56303c6178c79056202bc07c8c6d09ae1cac08380ed02de068c52e84a91692222c46d8acb142e2f4c60087c91bb626940368c35067e02946b888ef0ce20b146d741a38316238434786490ba6353408d85790e0a189448588f70bcd05be347850107d20242083c72b031631e456e88e1122e2cac0058a4b082a01fc34d84230d1e1c5c32487ab181e30bc46f8a110ba6353408d857915961c143128c010f0e293c4858a55058618c453d8b490d9a0d0c445812d0c3216c46ed89a5020e29ec31283350a022d441bb8396820f23d403687af186a172c19f8d710f922f4c4f38dce81f3192440940af8006238407c82b10006238434786490d220fe405788e7109e01445fb88af0a22109468c8bcf19f61454386862512561f8446f8e1711a20d045b98bfa81f3135c07c83e7094a192450885d3023615e40ac84891bf20db408385d307ba1f6c54f87e516a62b042798aaf0ddd041e083851112161bbc67d88f6820f17f41588aaf070611ac14040f98942237a001c8e109ae1a5407c800307b60ac4083861f1186077417e89490a02193405d835f0bfd041e07c872b0562238426b8c6d00060f6c0768bc1000a2b7448b8b2b00162d5437687ab181e30bc63c81a302de297408483ed0d362d7444581071802376c4d2806d186a0cfc05280d3149612a20eec3db11863324193876d07ce0fcc6fc85cf0301076e3b6862681230f6c15880bb01220e7c40d894308862fc4256849d03ba076c4968d81023a0d4c1a780b883bb127425682b107b6234443d867507260e3c24880b7019e247c19e8be1000d076e27184e906a20d5465b410791c2000c1ed80f909ae0ac434a83350a02041c5ac88d117f613741f48501066a20442268113091a12445f88427067a2ff20b7cc790e5631b45aa8bc1000a076c19a850107d202ec06680d713c2349c2ff816f10f5)) (q (ReplayFast.packedGroup 6 0x210c3b68acb0eb2203c3c38be501e603a452d809316ba222c01784d70d2a000c26b80ab01c603ac3d3896f18d217344218759126e1d7c42f87e30fc22d8c09587f100d6140c0e983e9118a1c7c2db8a7b0da204b430c89430e0e23e40008745002612b428f8c20805f2cb4017822b0d0603bc6b88add165a00bc1158ac91aa60ed40cb89a5046e273c2af8a33015e06ba078c0f118d204ac4b785cd01b630043f087e30d8a2d2c46d884305ea2d745658759116e222c3c38be50f061ca434180a5015a03bc56440f191be03b452e80051782000c26b8c791b061cac0788add0f4e01fc20b86ed141a31b46178a4b073e03e40028a4b11be0e7c52e87c51782000c07880ed00fe32cc06d8b2d169612a45ae822b020e2b245e9887f037e2142083cc01014a1a0c56e807f082e1bb44458d830e5631b463c8c2f076a02b44d28671057a01b40d78399186a306420088db04e103e64718bd114be240432e862f1372089c60087e10fc62b2c1d88b5d0cbe1f240568ac901a634040178aef15e22cb434686890d2a0e7447a40f191c2036a056c3b51aa602b2077cbd30b1221fc14a8c7c81d7360c26e83e9121a1e9c46f826303b22ff41498d8101cb113446f839f01d20fd440d40e38156000c26b87a711c21a541ce80e312de1c7c3f087e3043629ec42f884281c7000c26b80ab11c21a54462825f11be038c1cf8d8309ba0fa448687a70fda208c074835d0a6e113443485e31b020a7462240e391c62f4c60084d7000a02ac6c18b5511be03bc5e088e1122e2cac0768a4b0952034c5648add000601fc506869b16ba1f2420b86ed11161a54462825f0e5631b463c8c2f014a0ed407280ab1b060e7c26e83e910ce038c71f881b02be044c2468171092205ec2ff89e104ba03ac27a8943019e021c0e381f281cb269456588e1122e001459588df01da12a40698ac914ba137456e8905162a07340cb8237139e2094318808301ca35840e3811703e6099c0de40ef873e13741f4890d15de27bc3fe85c7078a0efc4f0817302ea05ac2158aa10bfd038e04180e5018a14f40bd8179130e355a06acc91155d02b60cb84068157000c26b87a701aa05640718aa90a5e14a4291896f16c603e405587a712de31a42e6893706021d643c640ab8fc61f84252858909120f9c3d38ba310fe0db417a8511116e324455789d9015602b407880ef01ea09ec4788bdb107a14ec17b87150bf21c3a07cc0d500f2238a074c39f1c79038e06a87ff11bd037607380e502bd0356470800301b614bc22740af8106070204cc87904c617fc326885080df14bc227402f80fe2b7444c82f880070014017806f0006026405789b1004a035446f815911c623540138263081a221c34c899d1bba192451180e301ba146420f861b023207e4313818512aa0f8424c866d097204dc2fe8c0b1a661d6470b40e3933a14542b9803f0ec21e5c6fe87d91c2e1304150873c81bb238c20688870a2619645078b230eb2078a06ac8e3110e174c2c485650d6a294464d8a010eb6172a057c8e708fe26c2037c06f0006237c13180d511c602bc3ff8068815f267447380af00222ff206ac06f0006043c46f40af8fa6239a037c0af16aa0264636802f0f562f04002806f005e3774001809901a901be4738c011bba2b2c43c8431181e30bc56e82fd129201a466c88430eba19145e9865910ca1bb417a896f00fe10543c388b50fc21d6448e878317ca2d7439489b9014a2b246ed806e81ab05644ce81cf0de102be017800308fe2524421864501aa0cd404c84dd000611fc002802f1292191466c81a914ca210c43288690c9a2b2c0c9850703a62d54636899d178230bc56e830d035e0374034865917a625bc3f0875917ca02bc43c8431108621a426e8695118629ec5f1809d0b62320c0008e4506da13141a68ada815f02bc52d839f041d037619a84dd0352141c0e9899d15fe265437280e3002200c4313852717fa28ac068841304b213e40da894681ab238c6c289370e821d6458d8c7e815f155c4a88a0d1b320ea45ae87c9180235c419f8c350f56303c20b86ed1116376c4d28a4b165a1ca45648d5318262b6429a8595015e273c2af821d01e502be3d58ad906360f2439583fc813300bc4308b0d0c8a192c04c802f0f8621e44d380030a5e2aa204cc8e7053622bc32c899300a21cc444f88370d5620d2049c3a9076227bc04940338cb229d4126402f805e02bc01784d700d2000c017800509ae360c5e08099039e0354017800509ae360c3958003021e237c6008c6d17822b7404c875d14b60fb4084891d0846143c63c87ab181e30bc0e9833509ba391c16a830d0352074407981af09f200cc4b480dd16aa084c0d140dd91161ca46ed80a5134a0cfc4e380e881ab1cac08788df180231b456e875d14b60fb4084891d0846143c63c899d0f56303c6178bd301aa2d541098a4b02de2b2c0a68d9903a218b46ed89a500da30d419f8d710f92023c049896881ab360c6368add0eba0fb4084891d08461eac6078c2f16ba222c3e48ddb134a01b461a833f063235c44cd8032815f238c26b806881272a2c14f403395ba292c44c402f8132000c287899d015e0354471847f005e000c05780d511c60564287899d1b0a24dc5d182b30f260f9c0e7848917ea1bc40e78a511746218469b87af16c60db40498074805f) (ReplayFast.packedGroup 6 0x1f443d787b10faa23942ad83b9036e21bc4a482dd05ae0ac4560826b00ae23940498091179e000c47283b900fa1d2c00583711271002e047800515ba239c0488bcf0132000c47283b900821ebc3d8855b036e307c560807d0e960e440d7886f11b62b2c2ab8951141a1d0c5ae806917a6359c470871f12920ac434a8917165635540ea8a5b025a366422986310015024e44288de80af2a7450e8c851c8a146412780b30cb21124037809300de0ac42248057049e09ac1dc83d1168a160c055803f05a617ac51689e1013a206c07d8b8b04ca1982049c8df153209b405640918132023c47080af11ca01040018bf71bc6062c048864911ce1a5408d85d31a9a1f7c3828625121623d2048c8df0562300c32488e707a21a541dc8331036e0cec16e8093064e0e7c54e8a1d19320244434851108e213c425f89dc815f23944738003008202641e8808f11c21a541dc8331036e21bc16e82d705fa09ac15880af0082000c0db82d705ba2d54064808f11c2001438f80410132000c43782fd0562239c6c183310d2a245c5958add00fa01a446d8a3f17a62b2c5c58d550aae019c52d8a4707da3664428874303aa2d7409684530c62002a064cc8519c102be46f8327012632147228a9d143a093c54c80b304da112403780ad8a8a23c43638325063e0bc44ee409391be0ac44378d8304d60cc41e88a3504ea35541c985110a1213c460d809309660372055ca9901ae09b46b6406f893a111c330400b859a2f0400586ed111631b43d583310772303c6008ac10e960e440d789511aa2034c18e8ac91bb60cfc2cd8d5300dd026604788e101b5024e1dc8c72811f23940208073000501060018d0f11ca023c04c864911c621fc4b3842900060ee4198804113ea285c19c83d507ce0b841718df90301023e04c864911c621fc4288003011e239404c88e311ce259c049802706720564324887f08521c5c34a8a3106da0f9c0af87a7028502664728003015618e404c864d07aa0cc458f826b0772093c1368a991522021c0a0874b05920792055c8e511c6239c04780db00d2026400183d511c621fc04783b90d0e036c1988327085227d4170847705c620440c0409f90220c9c43d8473098d026647288e3000a21fc473808f11be345404c80030c9a1eb438f86950fea1e04424821b06620ee456080518c9618e446f871f11ce1a542f4855b00a23834034818d07ce0db40af409991ca010604788e311be00144f9871f0eaa04b4623858911ce1a5443f800307721fd43c08af314421e2c3c982b30a420cbc04c8041006e00c46398075103628743f4843d0a2207f452a409991c6237c2c4871f10fe2884197804113c1023e47081bb011d024e32488df0e36024a047c8e10006023c055809911c6001452388e110fe235c096809f11c60264002887f148e15ea055c8df12c60f540a981570ace143c65e409f84c623b204cc8e311c2291c43f8aa910a1023e472808f11c2237c4598002811f291c47088e307fe023c049896302b2285a047c00511c621fc2c48003148e0ffc1be87f90e7216b4290808f0f5a03244a9846d0b2617ec4728d2707722784639816d1a7d024e47187f9000a21fc47280f7004e3722047c87f12ce2aa4423406f848621bc037407f8d2a1b5429b80031ac201b4462826711be0d0c1eb8d7c80e701cc0db406f98f231b439589d1029101b646286950b6e0a1a035cddb014a2694184806a80070bb4001406b986a015663c872b00d90106471858910fe1c7c1608a2114d616ac0f685c8805f2cac6a840138206181a001c8e50006135c0098699005e379c017800309ae004c5a788df01da2f040028c79008200bc00184d700262d3c46f87a7004e0f9c3eb87ed11c612945e6839f05de0dfc470850f01a901063958add169e297408484170f8a00545a58423165a23845258d8318da1e9c34c8387154e285c6008d1710862b2c5e988bd011e1f24445805510ca30bc56e87e10eb21e0c5f28571008101563db87dc808335c456480ac805f004c00184d7005e26c43d388c10c9211fc020869911c222446ca86b1168d00be00184d700262d3c46f87a709ba0fa4017894f04c607646c1890d01ca360414987510062278406e85c710d2391c035402f8026135c001806f1a06238c00188e109ae004c5a788df005e0e740c58261118a1c5c1cf83e909ba1a643d385150bae10443118bcd0fc60bbc1ae80ff14f6206c48c812d0686250c2138055013a130c3b1406f8006135c00988e1118a1c5c34c806f057217542da85a10d5e19ba037c4d7000623840098b4f11be00bc130890d073a062c4628717073e0fa426e86990f4e210c3b68c5110ca037440888a913c238f42ef80310fce1b4c07f8343040204b404e800100aa23ac3b1406b88be238a017c8e1073e0fa426e87a7004e12245e6845706b9004e0018013013e004c00184d70f4e01bc4a48645108600bc04c88df0e0e25bc3af8494805f01bc26b8013108621946c184dd0eda064c43c80030f4e23846c88721168e237c454802f073e0e840e58e3e805f238434a87e7086e177a009cb550006135c3d38bc1185e001456e8c790156360c636807f0e56105c37680f116aa02ac5e0800515ba000c26b87a700fe105c3768a0d1b061cac6368c79185e24341f484dd01c603ac63487f112de17345258c0111b6)))) (q (q (ReplayFast.packedGroup 6 0x12c419d803d00a2000c472800b0a66360c00384b1102221a442d4051975201d403e82fb05e232145b580611b65010e1e8805b145630ec0d88065198a0f9427b891e807700dc1dc876d10a2193402d805d0056031c086807d0e6900be05b811d1ade28aa003c02f0006002c29888e7000a00f447283b9000e1db402a88e10d2a00540218003000a00f4005853311ca0ee41e883311b06001c3b6884312ae005456082b10226189c69f807d173200ec1b88113070210ec03380cf1711010e5ee85fd0972331201dc1130a56149448782450b7606ac0d68d6c800f005400188e506620ee4005853111ce14cc00283d11b062b0419d803d056214ac292805111c21a540218003000a239400583d10562001c1d78037065200ec4f0400780060014472800b0a660ee41988d8315820144470871f000e144400a881b0cc204b44bd809d199617f4408876c8087237c6b48043008e039c07085a7048208f426080611a5a1234096833c8087237c6b488e506620ee4560805111c20ac44f1833b07a2206c330812d00862ea42fe807d0c26321426082670e2e02cc12a4043825a237c1588811023a12345f0833d175d00ee01a8316805f0054001800b0a62239c299800507a20ac403483af00b1001e0018005007a2394005853111ce0ee41e88331158201444708015056214ac2928c3708862c7451e8aaf088e03d42a28c3b0db600dc0178006802b00ec00a84b10006239419883b9001614c4299800515820cec01e843310a22064325864502b623844ce8751029a38dc021403b802a000c47283310772002c2988005158200ec19d82b10a1e26743a88bf51c6e3214021cb6b00860b9a00ac003001614c4472800500ae0b44470801480c31304086805d1931015e001800b0a62001401e80570eda015401d40578006239419883b9001614c44738005158214ac292805111c223143e6812d0cc203d4693881a80ab239419d83b90562143c4ce875102ce38dc642862700860542028c33b0a1e073c4ce875101aa2a74030403d8006002c2998867108500ee47080da805f090451540058006002c29888e7000a00bc32586450cb100be001800b0a66238c43f8850800b000c00585310a660014471879b00e600f45e0803115ba014452e8109082e2b2c6cc83ed00da237c607803b122e21fc4d38c6d12022f44295852511ca30043d588510c922d5403786ed07260e3c4dc81b31bb60ea45ae865f067e166c02a82431aa60ebc56489fb01a6015c017407391ca000c005853311c61e6c295852500e61934515806f04f230ec2a281ad0bf901ce001800b0a66238c43f885080df000c19883b9010e1d2a028c8e500da000c198800511c621fc01d8d15001614c447386950a6601bc018807310a2085c50e8a3f00a2145c1b18d551ace0acc4e040738006002c29888e70a660014471806f006e21fc4d3806d06620ee401d8d150d2a01cc02883d5013e21a442d40738852204404240518c9a000c00588e30a6201b419883b91582014401d406f8006002c29988e30a62239c43f833107722b0401d86950f3614ac292806f1032085c6498a2b035203440bf84f9082630ec1b5406f80da000c198800b0a62239c01d86950a66238c3cd887f134e14ac292807307aa01fc3268a2b00de263406689e080ff1a5443f89a708520e7c04f40738006002c4718531000a21fc036833107722b0401d8d1500e61934028407391c6000c005853310fe2142037c27918761514246809e80db000c005853111ce00ec46282f48077000c00585310a66238c3cd88e1039e14ac29288e5077201bc326850f06622674560806d00e601fc001800b0a66238c3cd806f0c9a00ec471887f192500ee068803a80ff00dc0188a1d098227ec15783a517ea1c42036c8e10a1e237c452806d04c6026c01181130246342c0c28211091a0892039c8e310fe162410a87bb05e901be001800b0a66238c43f88508077000c47088e5001614cc471887f07720cc4560806d133a1e6c0e783af11c61fd44fd8781190a1e4c5158c63007601d2036c50f11be053c04d83d50451015e04a8750808321a44338626801701040e3800a8083239416a800b80e6239c02b88e10082002c1588dab0d2a1c5c527851100062a8c04e8b8b11c9015e005807311c2185447386950006010429b88e5077221bc17e82b100da237c02b88e70006010447283b900e6238400587a7011601fc27984be80af015c03e8b291751015e158826b036e0b5c16e833107a22a7450e8c851c8a02cc02b824f00de09fc19e406d91c21a5438f806d149e2a8c288818280e7000c020807311c9015e1588e45049e2a64059826d00ad002e473808f0132024400580410c92238434a871705622f3c00183d111ca0ee40db82dd05ae242460f8ac10126239400180410c9209ac47087170d2a1f5451886fd0f621ebc3e882b107a202ac28c8153021a19645a28583007e2784515817f01fa04fc2468b8b0a1235b2055c041000606dc16b82dd0772238432486950e2e0ac42e0803f0b9630cc35b86ad0dde060c1bc409391be0e7c40d809311be239413583b905620f4403e8097146a355413a8ba9047e082c2848a7305fe3414179821e81272a7450e8c9910d211c44ee866107221f2a02bc44900de23c2005cb5511ce02445e78003008202641e8808f11c2) (q (ReplayFast.packedGroup 6 0xdca023ca9718821302017c003010e221401c84a2805300a400388e3000a0d5a014c8c3000e238c2528005118a0ac428885290a46249c23a81990926278c47288dd01ea238c25280030562021c01c83f3005e01640eb82cb079a0714721802914d900be46e844706d2206c2fe88df000613bc04380c30a7a2da46f4822f189210740f44029827624ba002c005002e230c46e80030052001c471851105be0b641f38b75005e13040588c6711c900be461800711c6144446283e70926112c0cc88dd00060054158898100f6011c6a281eb083a017446f83db0b8e00ba02ec96f13d62a42023c8dd000601ec5e78c5f11ca237c0a28c670232260431b82b70cb100be46f807b012e169c4978383008e2d5a014c005000e238c0e281c312c2005e46e8a0511b6045c313804311c9001600388e31b060b7c16c8017152e001200bc00311b9001600388e31b061444461800508ee2dd2002c8dd002e001447280870e2e001c4718d8305b20b7c4c0812d0052230c46e88c511ca021c00388e30562260428883db110a32ec35d8199016233440f5864306b21cdc562402991be00a42e989c30f5e1ec4323802f07ba116c4f589e715862cf42e58a7f0a32183c4b081fb132228dc04e857d0dc61ae2017c00513861ebc46f85d313021ec446288e50c8604b446e80870e2e001c47182b10a2202ec13e809d072200bc08c80b51b3e17f42c18d3b0bd900be04381eb03e20d640678ac4802f360c23d8007002e238a014ca9711ca021c279889319a22fcc5b180b10932127a00bc2d905be2a5c23e824c802b237400a806f001a00ca00ac029118601bc034800711c623141e882b10a22005428888c3118a001c037806d0052237400188e305620f44690838100ba082405080a3026204bc05881c318ce239200ac1d510a218e43268117002a255c5ef8017153a12d2014c8c311ba144400388e305620f44034844d022a01cc00a811d153a00a405b86390c9a06346dd402990a212c4440830b07d6287401488db005d005646e82b10876250c0ea849d095a287442886390c4e00c4248801480e7000c08a81c518ce2392036c8e319d6049c09084af07a20ac40368a9d0f2901be19888e480d32314288800711c60f4446184a507ce066416d82b108861e5419888e480bb2314003806911c60f4446e851100ba2392034c511000e231447182b100d201bc00388e31ad22372037c8c3089a001c4718511143a250c08e84c106762392036c8e3056207bc5cb406986923552033c55500ee1f1c52b89508047008c00f81a71b99001e462800700d1019601b81a103ed0186313804280bb021c1dc8331165219d2021c8dd060e009e00180268067000c4728543004f0dcc1498a96802b000c472808707720cc427781e9018e277c5cc400b91ca0ee400a4007800e002c49088e48017010c46e8003174623940ae81c50289001e4728007066223741dc80870016009c01b85fd09de0d9a013c2ad000f239446e88c5000e010c005851110c200cc442805d004e021c3d78731132601843b78b931889009e01387b11a6d009e043815900c20f745df81df017e278427c8bcd0552009c05d80cb049d00ce47288dd000e056446f806505760ad400087af00662d8c5b0406591be1fd45dd88611a6d018641180be8087237400181c306e62392003c8e508d2002c46e8003000a23144c08511010e001c46f888500c223744c088c5000a002c003851111be0414021406188a200e42e389e100bb00dc01885fd08b9015e00181c30795001e234815900062e8c0038519038627b41e5803f09e62ae46f740078a662e8c3fa8bbb10fe000c04380570f5e156c3438147000d016e54b83de80af13bc1d180b9093d002e472801f0036002c08288c311ba000c08881590a22015c02d8bc311c9016e46e811102b2017469880b708ca11840c38c370062016a02ec8dd038a04440ac805d02b223742328461154a11040608a9680bb189c0c28cbb152e04dc42c405b855e2a5a02bc103019e04e4232846108810156088815909de36f4028c13503d1010e001808702b205142778d9d16e2122408b8a9703d200dc6e88b5710ad00f629183608077296c46f8b190816034c44c82211bbd00e60e18be6805713fc27d89171632155200ac8e500720212009c48916dd002e2778776800f24840ae400591ba286446e8003038e0c0a001c003001614c429988e7000a001c47088c3080a0bd2003c00300160eb4001800b0a6614c400282eb00260f44473810b12921934003887911ca0ee43b68069002a006c01d803700ba00ac16b82ab052628ac20780a906250056001800b0a661494298800510f20bac4a4864d002623941dc885b0a562b0414284f9022616ec0d581ad0a8a021c3a54013800a002c001853311c614c447382eb00d1001e001800b075a000c0058531000a14cc17580130a66042c4a4864d10f223941dc8285134e216c43483451582001c01d84f88027000c005853111ce001429982eb00d2238a003c1130cda04dc2dd4005800e005400288e50006002c1dc833b007a14ac2928013006e010c0a981570b81004e0028007093a12c400a800311ca0cc41dc800b07a22b0401e82b10a56149440d8051086610d440c876d163a35ac2fe82790226004a028c003001614cc47283b9000a0cc46c18ac1000e) (ReplayFast.packedGroup 6 0x179201ac0a3085d009601288e500be239401288dd0106006400f85fd179e022c04285210086238c01a88dd0106000c217403591c20014315871709de015c55b8c490bc2129415883dd053a028404c88df013a023403e83bb12c201bc18a88610069017e02f88dd0106028c217405f91c2016201ac79918890096472802500be00d4012883b008601e4471405f91c2386a01ac09b11b9009646e88e5006a00dc46e805f00860094471405f80be238201ac489006a367202fc04311c600a427c84ef00b20a646f2403591ca2374324804311c6219c6ee82b1094a00d42528111005202bc4704035806a02c43f28bcd0fb60244042806500be010c47184a511ba043c470809709de195444280570ece0e7c4b0842c80bf237c53b805f0caa194c3b38c33065a23843d1899d025102c640a88e480cb0194315805f11c2043c46f4035810e238c1678d09051a238c2de84f9128200d405e40af8562143c0918199087611e409b81888087259c5d188dd0c9221fc21481170c4e010c472403b834a00ea023c0a3008d0156051805480df01bc46e400d91ba00344734039814600e2056c0a3131d02ae0e28c5e8007000c46e40a981460492015c02b0811028e00188dc80230044473402f805e239a014c02911cd01f603e88e6800b001447340a1888a239a04fc15511cd026e5de88e681330e2447340979556239a04ac60d11cd024e5cd88e681232004473408f86f6239a045c7af11cd02163d888e680ff1a9447340699156239a032c6a911cd018e4fc81f680bb00f446e88e5038e0dca01ec00311b9005600a88dd1a1e239c01e8bcf0fa21ebc3d8815916fa070c0e289e90a66239458f83d3077228941d9886f010e343c47389f7127e01fc1b38a3914360e4c65d84830a1900f600a81591a1e239c6d088e1000a14cc52c88a2802b378c01e88df0e36174c0318065007a237c00a88e30e36174c15f8b65058e0172032c8df11c616243fa8c9b0a820fbc182406390fe238a01ec8e50662237447283b9007a14cc512405d8e3621fc32482e8807b0eac171803311b9005646e803d002a00ca01eca1b11c900565e7834700b2287c4704011802200bc43087af0f6234da008cbcf0022239404384ef03d2319c0e281bb0392381c01c8015005e2f3c62d88e50022319c0e2808700721ec43d7829d05262a5c5db803d0de2219c1378c310eea311201ec041188a1dd442d4015814e0054032803d0596055201ecaed02a900560088087007213bc51484f901160054003805c805f1e9c471803d0386023c0e2802f11ca237404381c9002a06ec008806309e607a4003823500b9018e01e802f023e001447288dd0392004470a88a080bb12ac1f9836f1c32099c5cd403d91ca004463388dc805f004447288dd010e026404888dd011e2f3c01788e500ca17f401e88e3095605940438bcf038607140f08b3b12c20d9c155895901260efc119822f00e2018c1c4402f82c2239446e8011010e07ac27380650bfa0594471809709f200bc12d8219033e350c09e823104ae23840fb84670bba118c002803105121304042890f1c86027435186ca805f238c46e806509f20a944728011010e07ac273806f19a217f401e84ab02ca385404a891507162384288886d01360b64145832100d2037c017805d0a52094a04dc8dd11c2238c0b288e5007a004404381eb09ce025403284f900de334470a8515005e0594721824d11c612ac234847b0322061204cc4ef03d1025e46e803d02ca08bc038898d012b0f34031c3d90d42018a049c8e5010e238c2fe84f906ca25640f381948123004447188dd11ca021c04784ab0f5e38545e783f318ce316c27780391c0e07240dd81c5152e23844b085150596013c0b18041000a223c27c8941007e165c29087990ed1023e46e88e5179e210c277814b008216ec01384031891022e46e800d023d021613387191c8501fe46f88e30b1205644cc8aa913fe07244708b01000a0dd203ec8e100be1a8c310407580ea239a037c087000624842778039131e0572030c8e511ba1a140308d8300de2372030c117031a018203dc8a711cd01d600288e080e71e9c473406f946623944f785fd0006021c277803900de312419b83330d0a0572037c8e50006021c01c8293053206bc03681690d0a2dc2036c49900b501a6148827f01bd018e241818480bf294c2e5405d8276083413b88f080b3239c0028dea805f239c00286fa801b000c0438e13000a016446f8d83022a319c0e488a302aa005c006802e80b3360c38f8003010e384c00f801b000a04542778c6703d207240dd81c5046a1b3430c88a31086196443485151a7d00a6014800311b900a6014808711b900a62778029003e006c0288059000a2fcc35181bb112208d408a81e880b312945754051819e02d40f4402991ba000c46e808709de001c5f9864910a6045412385ba802b02d400880cf09de07a2008c00311b9001e0808050800b239446e8003000e00144fd8a9706e5003e02f806313c1001e47288c311ba00a400a8005000e238c15888bf117226042888ba700ba237c38c85d31256003455388670c7e0b2c1f3885d0ad2066438085fd08b20a0462287e5053a2a42006c011001e00340ae80688053237402c802911b601a60188157108621a45b7405d9706238a02cc8dd000a000c47289fb152e))) (q (q (ReplayFast.packedGroup 5 0x1b414e82df009e219c022802c80532374472808709de1f9424f401f91ba00040b280a311ca021c5e7811709de06a401c80ad0dfe05740f4819d158d005600a8000803b2384002801d11ba14545e788e50002021c00f806f007218dc46f80ab1242130200fc8dd003e000431b8b3d007e367200fc8dd0002007c47188e5010e145403488de803f21fc3434003803e238402c88dd0006007c47088df00e2238c472808700c600a41ed8bcf00d5018e000851500d1007e031800100e2007c4714071877a018e46e88e500c613bc051875711c2001403888dd010e0154000407180e6237447284ef0352021c001806300e2028c3ab88e10e2e001408b81e911c6237c2e38bbf0a7a01d45148e17136e1b342eb8619008501d646e800311be239427781a90b8e021c03580c505460a5c15a85d70b0e371a039c8e50e7501c646e88e50002000c46f80870b9e01a2035c8dd0006237c472839f11c21c5c002806309de021c0d4849f09f225b411c83430d9a186419380430f72208a034c039031d017602f804280070174001401180ba0042017c05d005d00a602e8028800b0174002406780ba228a032c05d054d018e02e809a80b3017402c405f80ba025202bc05d0125010e02e8e1080830174047403d80ba022a01ac05d00e500ce02e80848063017403f402b80ba01ea013c05d00d1009602e85e6803b0174451401780622372006c8df009a0362001c5d30005002e46e88e5010e00046ce8055006e0e6a000c8dd11ca000401e81c706e500066c188dd000200dc051802511ca021c006811709de009c0568047103a029c0f4400191ca002c47288dd0146045c2778025001a00cc04380ad008e009c217801713ee000459581e9014e30bc62d8bc11632018460084f901e6007401588dd16c6027a015c8df11ba13e40738d26803b2b2c031855715ba00ac6c1895100ce31b45308423003a23742e38d26803b237c52d8b631b3201cc042817d1112303c00e87ab111601ac5258088802f381c00b402591ba045c0208842802f0dcc04381c9085e01d4451400d91ba239405183730376238400281c915f9002e054800d11c1000e08b800b11ba000c5f788e48017238401288e5001a005c00588dc804b005400b401f9bba01e200ccbcf18b6237200bc8dd11ca007c47288dd002e000c0dd8372802f009402188e30032237432488e51766238400680a306e6091c27781c3038a381c27c81d7002d007e00f88e100b1007e0438034803323744728019003e020c02b8073179e17f456087e50fb60f74051898d00e2045c27781e880af239446e808301362f3401a88e1000a13c408b80a316b6) (ReplayFast.packedGroup 4 0x5447280a309de00f4003803314c6021c0008c01006a000c5aa8c2f163223840028b2b135e0c3c5f981c9003a0d0c021809d00be1864366826712d629740848a6101a60044124822307b60034034401198da14d466b806480130064004400f8c6e0172004c8dd000e2b74600800316aa028c58c806116562f04052800911ba300432f88e5010e00042e780688013296c0848a61149600ea003c8dd01462394043800111c20014277800f0a6e0dbc187811517e6004401781c9000e014c004851500962cbc02188df0bea18745c685e2801323740518bcf18b6003c08a802f11ca13bc0438bf3038a07240288133004606a400d84e5061e00041b788e1000a2a5c4aa829310ae109c5488c2d09022da401280090056009c2f7867d0e26015a003c8dd01462394043800f022a13bc5e781a90036139402880070266181c5f98001070a059400f88dd11ca028c2778087001e2fcc0e48115179e06a400d84e500a2001c187800106de0e140b2800311c2001428a80430c3a308c36486cd0a5208f44b5819b09362e8200fca970526215c5488481077e08b4534819a801f23745e78c5b11ca021c01c84ef0352007c00081650052003c00f8ba2801f238c1f9802d11ca000447183f3095605940018049001e0b2c4a0847b1b6100b62fe84f91892)) (q (ReplayFast.packedGroup 3 0x3e46e88e50002021c02a400b8042002a006c8dd002e00dc02d84f88013003c46e800711ca00d4004833f00062d540518b1915ba106c19180870f5600046008c0f11c200645e0888b1bb6003402f80430a2a01a40bb88e2801b237447284ef110a021c0008011002a30bc61a85a5001a006c46e88e10c3200c447284ef179e06a42e38087000200141ed8069009a0b2c39184f90d9a08e44b6401b9746238a008c0430a2a2484023400f91c2237c38f803d0066298c007863700222374472800107e62384002803d0082028c277808700861864366830f07ce30cc08c8c6701022ee41658a9680232e8c471400d91ba) (ReplayFast.packedGroup 2 0x472800111ba028c04381bb1561000646e88e5014600040e4837280030004470800500cd000600380a316322b742b7800316aa00045ae807700c21b144a8400180122394000806f006600f4006800911ca00045e788e307e6002a006c55b10fe1bd2005c8dd0016003c4728087007200040ac800d0025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000804081024000000800010000000000000a0008000001820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000804081024000000800010000000000000a0008000001820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000804081024000000800010000000000000a0008000001820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 60, 87, 101, 103, 156, 175, 202, 205, 212, 219, 226, 235, 250] 0x4000804081024000000800010000000000000a0008000001820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j16.mp hpred)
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
    exact (j9.mp hpred)
