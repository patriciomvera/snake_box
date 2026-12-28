import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822c457831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d85d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346584d)) (.fork (leaf 0x1d21e434867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x12e25449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d44a835)) (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x19623445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b819) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220438841) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61bc35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde1ac33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11318d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1131c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1be36c6b8d3)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c456831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744681d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a2d45689d)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1131ef)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xc21642a819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2402803004003004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x18e31461883)) (.fork (leaf 0xd219422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239464869)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c434831) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629451883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d2394718c5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea39452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21c434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x17a2844e81d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a625c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xba1340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x73066)) (.fork (leaf 0x1be2844f88f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1b434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x114195) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45582b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c437869) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x2022043e879) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219431845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa25449815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20238440861)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1be17c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f899) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ee39c6b8c7)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de39c53867)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x110197) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d432835) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea394718a5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb4561234)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae15c23817) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2844e895) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1c61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1a625449883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635469893)) (.fork (leaf 0xf61bc3584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x6d05a)) (.fork (leaf 0x14227c4b88f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca19431845) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc568ab) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842c851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ee37c6b857)) (.fork (leaf 0x108a0f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a232463889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e43b875) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b448831)) (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043f861) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234466891)) (.fork (leaf 0xde1b435863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x10c163) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1bc35867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d88b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846f8d9)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da394668c5)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc5582b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d81b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a432829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e460881)) (.fork (leaf 0x17a2744a81d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3703005c8b61682a04c038)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2444688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39857) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17e2ec578ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1161b3)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f81f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2644b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436831) (leaf 0x105603262))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2022043c871) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4e01c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1a432863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2744680d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4c821) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce19c23827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x2023846c8a1)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4781f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61ec3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xf21a433849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ca38c52865)) (.fork (leaf 0x102a03) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb5563234)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x1021f43d83d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21a433849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744d895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625449883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3544a855)) (.fork (leaf 0x1da1b435865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x20220430841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5d03a)) (.fork (leaf 0x14227c4d897) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842e821) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c48821) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce394718a3)) (.fork (leaf 0x106a0b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c456891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f879) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238460881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x103163) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1101d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722d459835)) (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x15224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x640a813024043084)) (.fork (leaf 0x13e25c4781f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19631461883)) (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d432835) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x16629c51883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32829) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e470881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2444688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c31827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10f1b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c71867)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xf61ac2582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x79072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432825) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x115195) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021c436851) (leaf 0x131832))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639471863)) (.fork (leaf 0x1021e42c839) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2022043e841) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219431825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd219c32863)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5989b)) (.fork (leaf 0x10aa13) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba36c668cb)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x114197) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2b45588d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c64859)) (.fork (leaf 0xf61d439853) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x12a824))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da39462865)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1131ed)) (.fork (leaf 0x16625c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469853)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x72064)) (.fork (leaf 0x17e2844f897) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x122814))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e434859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3cc728e3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c456831)) (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043f841) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x85)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432863) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1131a7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5989b)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e821) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x128820))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3946a8c5)) (leaf 0x17e2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x16a2cc52835)) (.fork (leaf 0x105159) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15226444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1b432825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c62cc51883) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433849) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11a804)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1822f45689d)) (.fork (leaf 0x1c61cc35863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x16a2644a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1141b9)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d459895)) (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2844f81f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a472869)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c434851) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xea1941a825)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3a473867)) (.fork (leaf 0x2022043c861) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ae35469853)) (.fork (leaf 0xf61b43582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4f01e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822fc5789f)) (.fork (leaf 0xea19431845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1021842f851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f891) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c53867)) (.fork (leaf 0x13623445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1cb)) (.fork (leaf 0xf21a433829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744d895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xb5d64234)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f613e8b2285b7228443542d9926e052216bc37b170e0dda16acb3505a705b42f642d1850a2c8a166c59716550b2e58e89bb0dca1c5a164c323063e051a148c32705210b1e0af881f0efa1de2162cb2b103e0b0e5698ab685832c8c1468280857f2c843c887e2857b106c20b814a85771e8c13c41e383c62c8215ccacb15062bea15bcabd16550ace4f689ef02910ac65768b2a855f1c6c58e42a99392273459b429f92e20a7a152c9b3135a2cda151c12d12960a7e4ba814c853b1c7c58e4291864a051a13cc79113de1de212fcb210fda2f1c3f3425d8baa0284114425b8b26095e1da83b3028d04b64a3812d129508d61c08387029508ae7e28fd4834f069c7034227834e3812112c1a71c05088e0d38e00843b069c6ff417182e2348a107c1711a4108360b88d1e841705c468e420782e2346a0cbc1971a2908160cb8d128407065c6884201832e343a0fec1971a1906660cc8cf883f7066467b41f7833233d20f9c19919e507c60cc8cf083db002c67441eb835232420f4c1a9191d077e0d48c8c83bb06a464541db81ee31ba0d1c1a318bd07560d18c5c834b069462841ad834a313a0c5cc41035a062c61941d3835a30ba0e8cb170d4d073e58b865e80ab2c6402a41cb936e2c920e4c3210a6d06fe3c787ea836b155c18283728367233452a88f68363054434b89250d1906ae70d83071c39069e6fd80011bf906860f08b2080930d640248360833f1f2c5d687c88337319c3518c68833333b40af8cee832f3424685818383061e4c0cc8b288307065c59041819a4a349c0bfc1bf0f522c820b8cd1702ce346207dccd919ae32ac5b58cac8017002c6698cc0801706c407d81a91926067464281a718ea068c632818102fe060c0cd819f02e2002c7e98fd117e9002e0058c0282e305c4608419f833e306a0cdc19b1851060e0c18c3882ff05fc62441818342315a07dc1a9033a03dc0d181a5194e32a464b8c911902320c63c8c7118be31440d5818b030230c46198c2d184203ec60f41ab988230f40d541b18352067407b8cbd197e32ac65681af194632446418c6f18ce2d5463441af995a32ac64a8b65192d06b60d68c1d029e307a0d6c181184106ae3988b1e8353321c0b08c88833b03dc0d38c7281ef06a40d5819d031606046218c45187a30c46198c2d184203dc60f41ab834a314a0d4c1a318c1069e0d381a5034231520d3c1a318c5069662580031899068e62c815118b506860bf819d188d05fe0c1817f186d060e0cd8183184d066e0cf819b1831067e0cf81a11fa23f3c5f941a1801630020cfc171181d06760bf818b186905fe0c1817f1849060e0cd8183182d066e0cd819d1f9e3f345f8419d80162ffa0cdc1711819062e0bf8181184505fe0c1817f1829060e0c1818b1f9a3f2c5f7418b80162ff20c1c171181506060bf8c130302060c7e48fc717d5060e0058bf8830305c4603417f82fe06047e58fc917d906060058bfa82ff30240b8cb191809002e58a8bf6801300245d5800a82df00245d4800a82db00245d3800a82d700245d2800a82d300245cc800a800f00245bf800a800b00145a3800682cf00145a2800682c300145a18006800700145a080068003000459f800282bf000459e800282a3000459d8002829f000459c8002829b2c6c58b8b3282972c6458a8b3082932c5c58d8b2e828f2c5458c8b2c828b002c58980088287002c58780088283002c5828008827f2bf4005413d95e6002a09dca99001504e654a800a826f2774005413593b2002a099c8f5000d04c64798006825f23bc003412d91da001a095c8e9000d04a64738006824f2394003412591c6001a091c8bd0005048645b8002823f22cc001411d8f32001a08dc775000504663b98002822f1b3400341158d92001a089c6c5000d04463618006821f1a0c001410d8c8e000a083c645000503ee31f800281ef18f400140f5800e18ec00240f3800e18e400240f1800e18dc00240ef800e18d400240eb800e18cc00240e9800e18c400240e7800618bc00040e5800618b400040e3800618ac00040db800618a400040d78006189400040d58012187c00540d38012187400540d18012186400540cf8012184c00540cd8c060022065c5eb001103262f48008818715ac00440c188ca002205fc45f001102f622e800881730c6400240b7862e001205ac315000902ce189800481630c4400240af861a0012056c30b000902ae184800481530b6400040a785a60002051c2d10001027e1668008813b0b2c00440998592002204bc2c1001102560da8004812706cc0024091835e0012047c1ad000901e60d4800480eb069c0024073834a0012038c171000101be0b7800080db05ac000406b82d20002034c0b90009019e05a800480cb02cc002406381620012030c0af0009017e056800480bb02ac002405b8152001202cc0a7000901460388000809f01b4002404b80d60012024c06700090116031800480870184002403f80be0012019c05d000900c602d8004805f00cc000402d80620002015c02f000100a60168000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x57c0b9446b82d211aa2b7c1670f4115b60a8807681ff03fc58e410982122c72080c1011639040e0818b1c806b053c01a456b934e2c9218ec005063913862708b2889d313a459444e789ce2ca2272c4e5165115a60b58574859f057c3bc4007800e0b3a2b3c99f164915960b78afa8ac32ad4595455990de2c8a2aacabf1655154e55d8b2a8a9b2adc59545458b2a2caa2a1c28116450a0e1418b228a6b054434645298e8a2c7a292c86b164507de4338b2283bf002430741a583ee077c6708ce301f62c7c6608cc71962069428ecc95192e146e37b8b2483bf077c66045199ba222146e74515964621a45e6886c877f2c8c44083be86530ca419581468a0b2ca42ee8b29032a06a2280cb25133e2f6c1f344ff9aae1fdc6ac44fd88ee051a27ccb210fde06fa08ecb2104be04743f9814c89ef260c4c58b368097012c0a54489891230fa0efc1df19950ec61d88f9889df0ec47cb419b833631aa231c46318f513b611d823902960bac1ff836089c71f94590433f842a2dbc10c4337867e08d419b817b097a025410b44dd9cda0e2473744db9d7a25dc75f44d9964a26ec1db89a111f6052226bcb251342047c4a344d586b202c41ad44d39bc207a46ef44d19b66363c6cb44cd930a2cda265c9b713620c841ac44c99142219a260c001074e117a259c6f310cd125643d886889270cb44cf4491832a139a247c36116920d720f3c1e71641123629a8b8d0a59122e59282a507cd10be17785bd097d0e5658e810916920412156c2ef0b5212fa0f6c237046107a60f488a9163d07a61568b2283b711cc2a084be835f138c59441a98ac610ba0cec14f0c91066649289210291065e20c8415166905c673683951cdd03de59289a317ba267a005c48b091a05c40cb81a31a0e06640f481db001603dc0ce81a919d233ac0d781ed192e325466c8cd718ce31a406c86ff163907b66378c8303da325c66c8c790e462c7a0f6cc9118fe323c6528cb91982333a0edc1db193e07b407d8cb483d307b407d81e9197233440058cea891b0604698448b9a6635020fdc1811a5d068e0fd848b03be33440d181e91975122e67381df199633020efc1a3196e32d40d781a58316326a0d1c18b03b632820c5c1df091612340d181a50912062a246c19b18d9122e2318c7c8913122458f8c3d0cda30ea244cb21187a014c61d44879bda001c6f744859c52001471544839c6e0cb471c44819dee114477c44719ed2150c7b543b187623e542d68f9287630ec459544699f6a05bc7db41eb9f7a00247df41e983b632940f58463033a32020edc1e908d2066c0ed446988c631fa0cdcc6703362c740458c68830334940c08b230f5e349a233c23b042a119604189b51639118e63b80a518f111860b0814a88bf0bfc19482dc88bb2cac491841c88b719543e644598f1e1fa222bcf4d0a123d3a1d2c92b0d2a1a321cdc94517be253208ecb21078a04743f34247874a0e6c0a54241846208a404d814b048e090459a444f8bba113c22ac3e308a7026c0a5444f831a0f92225cebd131a3afa224cb2b156a2f7c55e443780b2017410941c98aae072221ac599165510ce20380af081910be18284de82ff05fc3d78b228853249c59244218ea205321ffc237047208f40a5839707fe2cd220bc3610092131c25f80b9082d107656689df157d105e048814a882714f42a28b34881f1c7458e44058b6a08f410a43ff8a7a0e641b043fd89e213cc0a543f9818a031c0a343f5891a122c0a343f388a20df21f8c8d11362248c566894687df08d41ad43ed8b5211cc2ce43e7934a2c921f2c23904610f8e114822f00ea0f8611d814a87af22044428b1d0882022408043d5851a0a6443443d39e9a29647a743d19312263c0a643cd931226144c7814d0ffe2cda1e5c21316a2085a1e3c32d0a650f163f18b20878714d45c7852e862b0ea418a43c18baa167219dc4790a5d093e6d1824f1b49078634a8716815b204440b8b3680e72c8419d855d061a0dcc0f080ad00e6052a16cc93905b10efe59187ab104621a219ac5fb066a220459143bd8bf62c9459186e511021e94452886a877723e40a443b7964a24dc1db43b99f3617847ce43b791f226821cfcb2311020e7a1d8cf9315aa3e521d7c7eb17661fa21d6cb290aae14ca1d1c88110d10e7e59187a50dae228443541e596e207921a7c9d1069d0dfe6ae8d6e86e3368c11f8da4857f1e8c15f436f8ea61d54197436d951a0d321b5c307148d0d9e13f8b2286ab16cc10b43538a1e2cd21a8c77f0ef10d3e4558b02869b14b45ce85308633155c18c434b9efa05ac7bf43499102226413f8b22868f3af420e8ebe868b3d347a78a6514ce05321a1c14d1196253a1a0ce911d490cf678281691e0d0cce7cf8332867715741bb43358bf62c8c36b87a505b505b60b68fa8866705b47d3433194a6294459b42c78f461e44163432f95d22b8c59b431b94922ca218cc46d0a590c5e5948a4517d2292218ac5a90b2d0c4e2d7859886232c9437289a4861f1e9444d87f10fd50c36590855d03c50c2e3f887f5166d0c267a684f51e9d05b67d1816d1f490c0e412882302910bf649a82fc85eb0bd458e4301963a220436b871685fb24cc0a442f78fc62f243f242f58e2e2eec38a42f38f8a2f243e142df85be2caa122cda3048a3692170cb1d11020b2a16fc5ab0b35) (ReplayFast.packedGroup 6 0x2cac2d684348b0307dc5e585808d7f19440ce46bd847206240f246bb8f661ec40a446b9854e0a1a35bc7ad0f56052235acb2104be1fd43f8832e8ca7194c0ce4191832215c2358c35b17060d7a357c23b0d57026c11646a78d2e2b8435243518f560d42352c8d105711a6e58e869d0e9e0aba34cc6f3163a26d434e874f11020aba349c9e113c60522346c8c70b691a2e14b8b348d1317542f085608d0f05cc0a3468594aa295c0a646838d5a17aa1d1c1bd02fe0e8a046c08d0d031a8c58e467f83d20a9c2c041e584622d7c11941e3964207940f144fd88ea13f233ec2a1056a2cd233dc89d10ee1732205c0a50d66102a171c2e305b90c4e1898b2a8cf30b9c16e467783d20a9c0fb4675831e15c2339c0a10ce301f42f1433b86761502337c6eb0a6919ae4f389e90291199609081230b3119867658ecd068e3ac474a8e9c857326c44a341c98a8211b40e4416f937205bc44982b88cbf150419085328cbb2ca42ee819309bd193658e8157010a0412324cf291e79088e78c8eed044518767618ed68c273a6475946119d323ab2307ce731d1118360d58e5c8c17392472e44879c92398a241c487090518266d48dbe8c0f36a46e241fd83fa364a302cd7f1b25180e6bf8d9883e307c46b744d39a6e353a0c0c1811a91121669b8d48843b08043098ec4840308043088eae840308043078e9a840307543068e8a83ab07542698e7483ab06ac2428e5e835706ac0ea8201043a38420d5c1ab1c95075630081d50c16375a300c4950c12370224ac2070c0e36aa103c1fd0c0a36520fec1fd0c0636020fec1f10c0235c20f8c1c3040e357a0e1c18103fa352a0c0c1f1030234e203fc1bd1646070c24a407782a2031403f80768bfb2c8c3d988a10dde219a238c9d30d5511a6549866087632a4c54341658bfa05920c5c18b0c3906b60c58cc7035a11c466f41f1831607c42348cc886970d2c1d846158c2a0ec230cc34b0c31191e30a86188c8b3d2c7ad46439e923d6a320cf4b1eb118fe7a48f588c7b3c8479b463b9e423cd231ccee3044d18de75d8ed08c6b3ae476846339d763b3a318ceb91d9d18be7488ea68c5b3a4c752462b9cd239fa314ce6b1d01189e1068e54834f372c0d346259b9a069a311cd9f1b6918866d08db68c3f35dc6c5400b801635a230eccc703e1062e30e818b1939187664c8cb283d73eb40f5420f9f5607aa102cfad1f6107ee7d58fb08347068c6a941d383463542005c1a3001635520d2c1d31a75068e30e81fb041e08140d281a31a0918760e98d3e8c37074c69e41eb9f5e07aa0b6cfa102d90ec67c883b08c333e3c1d844ef9f1a13ba30bcf8b09dd0d2e7b3834a8c2b3d941a544899ec61222240cf610911118e7af8462844f3bd411342259de6089219ecef1067a120477f433d867a3c32309ceab0c233a5c307ce870c1b39c4269ce5b090b06ac723420d9c2e0832105ce150415080e70982028907383c10041ab843a120c2428e0d0356387a242c4851c59120e2418e3a834f37740d341f39bb607ca0eecdd903b9121e6ea81d4843b182c10e84871ba6134c6f14487890e37c2305cdbd0c13369c303cd910c0b35f4301cd6d0c03356c103cd4703fb060469a41f199ba06b20c0c4710302081c0fe8cff19b607c20c0c1811a5111c66628469993232ba0cdcc2d033508ae615819a83d708ac0f584691f7507ae0f58fc2845708ac23884691f7111c60f58fc086970d2c7bd84711ee10d2e1a58f84891312247bc84711edd12261a58f8288c7118c7bb84711ed9118e1a58f80844f089c2408f02844f0cf47884225844a12047804225867a3c3a111c22309023bf2111c33d1e15083610682230356389a111c4851c6908362418e428417082c10681ab1c4908362428e328417120c72042038406082c0d58e22841712147184203890638fa100c201040606ac7104203890a38ba100c4831c79069e0d3820109a637aa100c4871bf107ce11381f309a637a20f9c4871bed077611281dd09a6379a0eec4871be9075611181d509a637920eac4871be5074e0e9820d034a340c10141d3830234b20d6c1ad041608040f98d00835b0604695419b83ba118c0cd81d5035a074c24445ff8cba00f458e45f79ee6157c7ba45ed9dd2072c77343ff84760ffa1e6c98d0799096e59585d104b505ce0af81b9031e05ca266cebd1d7e112c26645eb82a21a4434645e982a21a64346445996421fbc22c44b396462284259445f8002117a22dc7f308b5179e2598b22874b054436983a4862b0c54595435182be0d422f2c151014201da2f1c15100ed107620e8b2a87cb06241f2434f82a201fc1d5807683c32c7436e81e0801300241a742bf857e2c822efc00916050a16591828d050906ce00281b284f3057c13c42bb82be0aea2ecc6f9103606c22ebcb1d0e322ed414e45cf964a26845e089a885032c8c1b38b7505010b1e4f782c6861f0c3c59045cd90d62c8a05dc161017517263f38b208b8b1fb4590459b8b362caa2c9c5931655137e26f8b288b871fa459045bf8fd62c822dac001117d16c60b58a9a8b4f293459445a3948e2ca22d0c00511ed16665218b288b2f292c594459582de1822082c1051639164638b8b1c8b131c5458e45878e322c722c0c86d164515fe4348b2285bb000416e4579800619fa2bac9a1164915ce4d18b248ae3))) (q (ReplayFast.packedGroup 6 0xfba3d0c551164a248c2fd857d0b1a15c40dc8b210f520f3c59187a50a822c9404683cb012a052c01d83ef136e2c7c2648795154e1d643d047a9963a0e7c58f478d8f1a0fba3c3c23507e50fbe19083ee8aa32c942fd8b230de62c7a20cc2f103b510560ba81e784720f2a07fc94d05e205e425f409780060532047c8c9159a253a046c0b3016e123a03acb250bf62c8c03a86f3163d01d604b8527011a17ec591857d0b1a01d404b808d0bde17d4047841508322c942fd8b230bde17d42c6858511022c7c19a8795164201ac2a881970cfa07b2047cb1d088200ec07f854f032d01d603a808e82b30bbc20b408f857a2c8c3c38571011e16040f481e480eb207403a82bc81ff2c740ac829501fd025e04b808d0bf615f42c6832103cd1e8643d8179013d1e7e4f3868c80eb05d42b8807504251e765108a168f372c9437289bb0ae91a3647c868c8f3311043c0479782fe14ca0f3cb251646079c29981b900da2c841e78211110a1e5458f43cf9646207443d851483cf2c8c59286f3163d027e14c8210813300ec1ad4097811a2c942fd8b230bde17d42be858d0b0a147c28b809903ce025c04f85810de62c7a0f3c4150832104a04fc1e7013e0d7a0f3c1e903ce228458f4097903a07b411b809704290266035809900d62c94591881d10f60f3a04cc2130422026429e81968f2b2c8c0b98b210f271e9416d478d8076052a3c5c1490566236447c85b48f0f061c15e473f80d605ca046c08d0a810f3e1e7851502e62c821e7cb230de62c7a165cb2507e614040c2c6f3163d02362fd8b23030a1cfc591808d164a022458e865b05950b8658e865b05c10f2657681931651061659285fb0afa16342c2832107920f3c1b08049016e052c0c280891639061659186e5030a20740ba81730472061c59082170ae21ed41af8786830b2c8c440857f0a2a05fc0c28b208f0f2214292418582ea06142b8451b8a362c7a17ecaed05fa2b02359c6ed0d651e0e080806102051726590889f0b9110863a784208f030bbc2a083588eff084404782148efb0ba41b046c391421b0a1a7c0a1069d1d0e2fd854c885f1504217472381f633021afc1e904610d5e1ab8b8d06bd0b6e37982da8e2f059c0a645f78e4625222f6c5f70e2d05762fb85ed0e8639f47478e7702b91b3e2fb86ce8c2b17dc30a46398bda18e2111c7430bda088a231c5f708c50cf62f6833c8c3708ac30d44838dbe120a0d5c22b0dbe066c0d58e6284071b7c10144958456066c24a8dc484171b7c10546278dbe189a0e9c22b03a5069611581a4834708ac0d1460d833608ac36f860c83fb08ac0cd81fc840f08ac0cd82068403066c36f822b040107560cd822b0dbe07547444181833608ac0c046018456066c300477b833608ac24a8dbe83e308ac0cd81f081f708ac0cd80fa8c3f002c30f46478bee191a1a5c5f7069518662fb8618891317dc24444818bee120231ec7430c7918ee3a1863a844b17b411242278bda3b9411347798e863c723bbc7431e3d1b7636e86e10291064e0c98570837706dc0dd8146899313245914775838a071c0a347738a662ddc29b477186e236c23b7c84b109205323b6c94917a6252a3b5c929125605223b4c7cd178a1f1a3b3c55d038214b2392c9b50e490a06591828d05011d9666c875719ad1d8632788910f89070e0cd822b03860dfc0f884ff1a891d7e4db856a8eb70e0c1c28b348d4708d417d837c87b30bc41ec86a3128d1d66044808b128d198e47d864b936215d20cec6630c9606723a9c2a705a11d3626e8e7a8e971d0c2f68f251cb2393c7308e7d1d1e3a8475a8ecb1dbe089478f8f310e8e3cb478e833d1db63b1c7588e9d1d1a1d2626e8e768e8f17dc7a387150c8a1864240874582da185c3a0c3330e810f364d88b24827704ec1e6473f9102022458e400b845634cc39f800a8e873c4c23c8f14845733ec0be8cfc8337066c2ff822a8e833ecc0f5473f834a068a39ec5570a711ce637886690ca5137e59483050aae137a01bc041006e00d20d4c1a9165110ee21d844316691cde4db85ce8e6711444e784108e631bc4334819c825704ac2cb472f8dda1bc40a4472d8ea61d5459b47258d42251a391cbb5129d1c7e53f878905e50bde17b8b20825704ac2cc471d8b3e16720aece8d1d463ad40ae438f871e052a38dc53b16691c663f7814c8b931fc42e447179e8e191436787159eaa3d5c1848f391e811c4e46185b483eb355c0fa8d588e2335846b1870f89fe1c366a28484835b152c2db859483173ac476340fb831603ec0d64709807a196c080470782b2001a382ce77020b39347304045820a0114080442d9d7a10b475f4703965206bc5c384e68e033cb47a046ff8106094c19f46fd860e1042377c5ab0b390f4675e83d11d7d04564a78115128d1bae6ab87fd1ab11b564688a1682bb18dc33086391dbe18ec11286d482af336466b815702ba052a374ceb51d951b9e7658ede8dbf38241788e0a8db72f0c3e346d58c7e3c7c36786d39e621b467a28f548d9f191c240816d0c2e07ec199820e8d9b1e8c3d381488687360c6cb42a385460a7c34f83428d671acc29a46cb963a270c32d86c9963a1a8444885908d8f06f429646c5837a1574296428b96460a2c14d85428d83220436046a58d3e1a92116c22d16e208ba361c87b0d831e9443945ad959a) (q (ReplayFast.packedGroup 6 0xef605f841702be032c03a85fb164617bc2fa857d0b1a16142c78179077a0f2c05784ed06ae15c40c981831652036e110840d07920bf42d180db06050d5e037851f0a5615445a4823506b902be5928b2302be0b641de850113620edc2ba8303065a2b042c08415015e147c0bf84bf0afe23441ff40af879202bc1ab43ff8eb2027a1abc41105f2052a05fc15f164a032c16c85fb0bde17d42be858d08a214042b383e7065a26dc26f8179077a0f2c11e823707fe00ec0248357017e104a1ffc3ff06c215022a8c5710a3e0d8402483fe877b0ef41e7857103722c82276c5fb164615f42c6841f030e105443d81750afe05fc2b844df8bf615f42c684df082a05dc0b983cf1641137e592815f01960b6428083e7136e1504175814b00760fba20fc81d0829105e2fd858d154e2c8c20b817902e5105e59087a509922c7a1b5c237047a26dc4d882a502d6150459a84ed073a106206dc8d90df9032e2fd8b230196207420b40cb81b6035c2fd8b230b0a15f42c6836b0bf617bc2fa857d0b1a16145568ab3083e1054592866302f20f2c11a8321164a032c1f389b70f19107e58e80db01ae2c9459186b71102193c29289b50bae0f9c3958b1e86d71adc2bf841f06d62c8c2c081e900d607fc118436b86d606e459084c9163d107e442821102f1105e06d80d70cd62c8a1b5c57116461cfc59087b309922c7a1afc9cf163d0c360d284d30c3e188c0d386270c560d04318863909fe35946ba8d871b3636c46e381f3041639447328e7b1d1e3a8475a8ecb1dbe08943bb863d0c7e1c441bf8d730c0a36143048d97090636b43058dc30c1e077430882030c3a393411184871cee3a3474e86131d8e3b6c19e87791e663cbc7a28f411eaa3d442408463069613bc0b6874082770c1c18280bd817a2ca2065c17316420c84186806f0a4e137c1f98307060a02f62d38bc70b4501d62fd8b230bea15f42c68551082e01d409d8ab1103a2ab45538303017a05e42fd858d02e62c841cf8b1e817b2c7420a8b251246198c190823502f20f2c065823706be147c28b84130ae2064c05e818316520dac1be435f8642105411a8179164a248c046814b00760d741f782f1136e1d6404f8795163d0c362b881930306061c59485970b4608d4546830707e504ee0bc85510bf61634591858102e62c844508b1e81832c8c0dc8b2111021452057c1e908a22c8c02788a1163d013e59080470aba0ddc027830c8117107c2094075882e154403a85fb0afa16340458aa3156205e405781b902fe2c842648b1e815f2c944918b230ae2064c5948be50a8212fc26280b305e201e45338a650296000c0a6898f129217dc34f86810d222c7410886b707a9022e1908551164a17ec2f785f50afa1634057806b011626dc4da89b1163a061c1de83cb0f1a032c05b80c102960e8411b8b34811716342fd8b2516461544057806b00de064c5948183082e01d4491857d0aea1e84412881d154e0c0c35b8107031e2c841af852504be0f14442888111061fbc5458211163a04ec045894a8f4302bc035858d0f4217ec59185510f4a132458f47a182e62c82340c08b0d011e362a084198d6200ec27643bd879e1cfc590435f9646228458f416986ee0dec2af83070b3102be2a88b25124617ec59185ef0bea15f42c68585083205e42b881b90a3e05fc59087b7015e17ec59285510b1a05e42b881b916420f3c28f85ef0bea15f44db89b513622c741e5808d01960ef411b814b00760d6c06083a1166902be0b48b2500ea248c2a885fb16460f9c22885750b1a15c40dc8b21079e05fc293851f082e2a9c18183bd0cc6041c11a84cf06ee02bc0a5803106ba2c7c17888a10f2a27444a7825f11061fbc09d4169958216045668ac903d20d7c262878d03da032c284816916691e365918ac10b022b3456288a31136131452f8b368cd721ec35b857e899f0fcc1f344198b1a161426f44178aa22c9403a85fb0afa16342c284170832133c03784df0bf62c942a8858d0afa01d420b85850832133c0dc8b21079e147c19685270f2e01b4037812111f22b3446480db01ca19ac49183bd0f1a1ee43d0830509d51ee63db87b9178e169a3dcc5a3155a132458f43bd8afa161411c841504620ef458e47b7955a132458f44cf824223242678b2902f215c40c18187031e2c843db8317151a197a3dbcacd12462c8c5288a530f6e17dc4a78949163a022c1e787a5013e149444d88a305491e363db85f7129e2c744db808d0f191ede4c786850f0f000c213814a899f155c32f44199192036c072866b164a248c2b385750b6a26dc4da89b1163a10640dc852b0a4e2c841e7830707e6105411a4419899e26c44db83210831133e2a08571064202340c3878c883312dc25d8177046a0d8220bc551164a248c2be858d0832105c4f68123165215d44db89b513622c742a08179098a0ff4279803b07dd105e5928075124615f42c68417065a23e4090854102f2076c26280b30f4201e40c1806f0296197c001855f099e0c6c594859914ca299c54f814d131e17dc4a787af1639105e2a88b25124617ec2be858d0ace15d42da89b7136a26c458e8541082e150403581db098a02cc03c814b00760fba20bc321011a105c3db8321096215c40dc852716420f3c1e58307012a1e1a3dbc4c502ee1e3220cc17908311ebe4db87a98076) (ReplayFast.packedGroup 6 0xcf47618edc8417082c36f820d1cad19ae1058e528cc7082c728433d867a1de2112cee10449192e1e888030ffe1332194c6f7163d0a6614c8899163905a637a8b1e80e70b5c0b4404f809e01ca156c329028e13f4156461d88a2162c58f45fd922e1a5c35945e98f4e1ce22f1c67b1645177e5958acd13be2ada2ecc3ab014202042f144919652174c248459b926e1e7a04bc513012d163623a83a705ce117a141c283164506b621f81ac8b03160459141d18d020742269c61b09a5162e59289b50db20f9a2c1caed0aa9154656985528a8b20742a6452b959a2caa293c5410a5d146e76f8224851f013401a4289851e0a2459a45198cb617fc1ac4503851a085223ec47b08fa051a27dc6390c75124e1e98b2880a7014c3368b2080bb26d41f3405980b2017410a44379d8e08263bc8edb0679016e592857508ca13ec02d41f99aae02b46ac4069886e160c2bd858b00d208240fc85fb1646016c0bf87a502462c8202dc05b0a0507fe3ab8b1e83f3017c21b806903f208242c1857b0bf62c8c27d87a5045a2c82034c57b00ce15ec21b85830bf62c8c03481ff0106016458e888109261e941168b2080d30184281406780ca01a410a406180c2019c10a4515963a0abc5d6840e8a131fcc38c4503803e005c1f0809b017513ee591806900be13ea02dcb2300ce016c27dc215110a124a276c039028d10de276857b086e007c00b858307c2085c1e58b1d113213ec13584930f4a08b459044fb8bf62c8a27bcadb0ac913d6373822489db15ec592823b07962c7437285fb164513ae18483451651139e30e822289bf241c72244938a4a07a4117441f964a1e6c1ddc8fb077510665958545172a166a20bcb2909e6063438144158a36325c391440b816e052a031c21100c6085a200cd971b590ffe3bb86d287db2b4c39243e184720f820c9c1c7001a0c9c01c8192879300e41ac43bd964a1bcc17e435b8a7e1c6a1abc32103690d4e59289b11246198c1db8148861b0ea42ea83ec85070a0c5b1827c85fb2c9449789cf0a010b6e1bc8b8506ed0ab617f83a70cf10aa6576841c84432c94491864a8327051c1fc8034827f2c744dd865b0b0d04ee5928923136a15d2086c299051a03fe16d8b2281b73d347a7845706a5035e6d1876f1b49032e1ae8b8106b502fe2a083ee815f150420c407581960f9a037c58d0afa17d42f785fb16462c9403a80bf055201bc05786f3163d025e27a85111652052c5328096818310f459a40af964a248c2a08b23015e207420f83bd02f2076c26283cb05d61424287823702962cd401d843d073a056c235835b08a2124a057cb2512461504591817903b6131415682eb09ea144c0a58b290006299452f8a6714c605340b98b210a2a21ec04f86810b02220c43b88a309ee0a9407f406f80de05e2052c9b707cd02663bb8f3080df2c942fd8b230b1a05cc590806f0de62c7a037c2a9192e1c8c05280bf00ea17ec2f785f50b1e15f42c68585021a2ab45598b23103a0f2c11b823d083e035c037851f0a56149c1ab8f5d01322c8c0b98d4301ae34cc242806f0f4a20741b885191b1e35ec20f861b034639145668ebd1da62c946dc8f9b1ad63a0c5288a5314b20f4c72c84dd046a030411a82f1164602bc1f985250156027c0a587af0eb103061f389b707de00ec0a582e901563a54275837d1e720c3458f8ea90f2a100406d40999652139c27d80c1166a052c21e839d01310436591858111422c7a06bcb230f4a20741e58acd164a15c40c982211652294452980db0a4a226c451848b01ae29f44d9856481b72c9442888771106035c2458a8b0bbd035e228810c814b2c940bc8923014902be4508b1e814b0ffc1e48b2502be04fc1e485fb164604ec2c785850b1a15f403a82a9077a02fc5668b2501ae140422880af014a0bc459480db164214541e78191013d04fe0a488fb136215d2052cac1027e035c228815f16460bf420680a502e614d45908b1f0d0214544e5809f10fe21d4198413b827605e21ffc3c9164a26c41db43c9964a17ec59186f3163d0ef65928ab313620dac3798b1e86d72c941db857511f60c0a07ec08907e103e607e80f904210aa60bc858d0bf62c8c58e8b2511021e5458f41238aba197a086c2a90819032e2ba8451079103062818a59165102fe2fd857d0b1a02fc0658179163a2ac45578aa302be03045928b230dca076c17882ef0e4a26d41ec8575128e08440918695110a0524086857e81832c9459186e50182277c0c98b2886bf1bec37c814882772ac459285fb1646163409d87a509662c7a0c8c0890d020ae209dc1731641036e0dc8190819705e42c680db0bf6032c05f8ab10bfa2c7a06dc1731641032e05f85fb1646032c0dc8b210f6a2ac459284b3163d032e05f80750bf615f42c685850b1e15c40c18ab1155e2c9459180cb0df2064c06d855f0cbd036e18b8307163e102c2ec85e9013e1e52065c2b303262ca205fcb250bf62c8c05f86f3163d02fe2fd858d017e2c740bc8b25164622043ca8b1e817f05e41de84df017e105c065807502be2c9416c85fb164617bc2fa857d0b1a16142c780db037214ac0bf8b21079e0f2c1b58b25155a0d7c09d841086d72b042c0857f027e226c04f82f101121a043ac8949027a0daa06dc15f164615c40c98183165205cc59083cf01b60f2a1e4c32d009d)))) (q (q (ReplayFast.packedGroup 6 0x7566b5873f0a3a39640ea472d877218643a246bb85e2123a354cd6b0a3a34cc0f846078c0a16a630381dc8aa3014c1e2440988a2273c204450382f21ed20efc44d03bd134646887d8898f2cac4918550898b367426844c38d7622844394471855e2ebc14e43c99b1e366c3b8435f88f21dda009c01316490466591852502310c562638b6f09850c1e0c181e483a30f8419f412b8ab6153c3b7411991422c7a009c7eb025e004c5958119021e0c4c3ef4119825e1fac08c812b00262cac3ef85d5107207420f3c0991e890746595847301e616ac166842903a211c441688268257004c1898b2a82370c1c5954119825e004c59587eb0236046409584730abe0c843ea8b23103206cc59585ab08e6079c49385d50599079e59585ab000a17dc3ec894f163a26dc0f380bf08ce043458f430788e606ce59585d50629019e2ff835880b711041e440138fd604bc49180670fb22ca417785bd0a8206cc0be835f0026299426384730aa9004e0098b29025e1fac49180670fb202f418388d711aa016c2aa44698e5a223c09f43b188821ffa02dc7e300b50d7e52a8a7f142d06ce594812f0fd6049c491801300ce1f641af85550fc606ca1afc0670fd604bc49187d905de16f40ed8554836706cc18388d711aa016a0e8c5f70fbe043c0e840678a82019a0e7c6090905019e00989230fd604bc59480050aaa16ac0e780bd060e235403389230aaa1fac097810f104a1f7c3f18b2280cf0c8403387e316462c7c411835f0d7603fc14c8469002e00641d840678b5600142fb894f163a26dc0f380bf0a062c8c0334469800a0f84030817b042d02fe0a5803b017d079e0bd81e687630bbc0a5823500921f2c4db837b08a20f9a0e7c9230aaa2ca407980ef0d0a29940e784730b51073e491855501e61fac09787df021e17dc00981d10baa1aa423483b1129e26cc4db8681163a2ca453280ef0d0a16ac23984c502f205ec0e780050bf62c8c03387a90295073e1e083b5052203cc59480ef0d0a16ac53284c502f205f452d86ef0a5e095c013814f039e2c7401c8a850a5e0bcc01582990201004e49187eb025e2ca407980ef103a2c8c0098763000223542da80bd065a1a1453285410aaa17ec239852f038e07143e68b1d0b521f7c34080948b530bbc2d445e58a8211043c08039026201de05083ab00ed004e09789230aaa0c8440e8b230bf61fac2a0830d0bee1f7c58e86810bca17ec0a78095002604c23e6c7fd0f9a16a62d484c68bcb11cc1d982e508bd02560a383f904ae179203cc079012a0792400c2ef06c11ffe01d8362826313f43ba852e824f049c09880bc8ffb1a843ef46ab8baa1aaa124cda3049236923f6cd7b06e2360c20047eb825204cc05e47d78dca1f5a3f4c55d06420dca0b9c17902e508ce1f082328e471c8c28ec51d163d1e866c28d970f4104be092812f01791f9e59289b10332173a3f2c6631cc91f8e2fd830c862717541d485af059a2e8c189405b96460c0c55988230f66053c59185d50b562c943ec835f11f60c341d4858d0a02016c0378451028e101e05084068fc311cc3594253846a094c3ad47df928a2f744a447dd82f6084a3edc4fd0ee51f664d8894e8faf220429245e991f617a23eac54108e61dca3e9c2f9089a0df23e8c1bd0d711f3e34080891291165e18d8bd90b2d1f3617882ef07d91f2e021803106b91c5e21389890e2d1afe37186be848f39b41238e6e8f8f07746d68dc28f8b0e9c0a347c1880e2e4420447338e66158219ec679067a08ac36f819b043a3b720eec67903b9120e33c848283e719e40f946258cf218920d3c679034d183633c860c83ab19e40ea47bf95a6251a399cbd10aa91c5e38b814a8bdb3ce4594866d1e8a17b43228f2d0d9e3c941e98f548817095c166405f88a21ccc205841100be101a316c55d06990ffe7268e670f7618a4747862d1d4218c475a84fb1d9618fc28d83ff0d9d1eee733874c85872cac49182c28f732cac49785608f6f136c75447b58b7a08423d7c9b7124615d2370c6690dc11e861b88dac8c933d447a983d31e4a19223cfc72f05f90e3e7a68f4f14ce025a0b8ce6d1cde05c41c745c58b8a16fc029855f06e51e6e43b8883166d1e56002814c8f1b207436147798472085a048c091098d1dde0bf83c280cf08ec041821500ce2c7a3b7c23d046e2cd20d8c82103611d8e40f88210291030622280c08a0708ec04185028ea7079411c8454881f2c742078bad0d3519e66e882991b9d068e33c81a30e8235320d1c1a31ac91d066ab8d591a8a2de46a1473f9d0a10a474140979e9a025c7a746e18dc21afa39cc2f9082202dc1bd45638eba1d8c0a640678f4a0432030c14b07c2021c02cc06100ce016405d41a9965206a42b183051736138238dcea11eaa3ad47a28ecb0a36026238ccf39147e3cea13fc27f16451c460e5894a8e071b5c43946fd84121bee7638ec909b63aa430846f996460a341fc83668def17fc01a405380a62c7a37ac9231649103e58e869d0e9e103a10cc21716ae0862373cb25125e273c2b346d388a20d5a35bc07d0ee91ace59585ab083118863108d8f1b35164e2fd83f50b2519ee2c381130b2118f614682868c772c8c0de87528c7318e431e4227844e18f2101c2270c7507760ee820283a7074c6b246798346359a31ec7770c7919b63bb8f32841b) (q (ReplayFast.packedGroup 6 0x2a0429b452d847222ba053c7e3014e163c19083b50aba1d9c459852c8fc722dc2c283210aba197c17282eb038206e40a380a1045a22d41f0479b9d5219243308209044a1f8a198ca5114a62c9437983e713962744198879b116102ce1f280b2917322d422a40b388aa02cc206481f903e3d3245bc5ab0781122e4e5848a916b011c1c382da916706e40a348b194fa1592457c17b07951bde02686f6915b196448989109153207443d8558914f154c5f4854c8ab315fc5df8558914b1b942bf48958c5e2252443cdad03e51d4633188868457399431483411c9a08ac730842d02e2057232bcb1d0cae1d442c3489d8e4622720f5ceb11c9e07aa451ce7b0c5d1746595846f0ba20b3244ec4d310bd22662fd86f516552256413886d9cb21374436483b9c9a20ea0f5ce61106d05b60b681ea8573231415c459d8baa095c2ce48939b1e0772446cec704490f1659088a10789138e51384e2911719ac73247fb9d920892349c43d0edd1a36349868d029116be2d783a90781106672c8e4f1cc2137442a420f8b822b3420c41fb83f6083a203c5d5080d158e66c856319ad1fe63fc87fb166d222607d8484910f3994442ce7b0f9921fe34a841e90fb184c37e486b8eb20842413c7d9104d180e6bd8d830c0621aa3d4ceb71d950e5e6bd820706e2073a129c76f073a0e5a128c25304a21d6a396c66d1e8a0c247aa86450e5918961fc8b1f07722c720c9c011001e064a105c6250415069e0d3820a8c4f18943134205834e189a0b6c16d040907ee0b681fa8c5f1ea431747d98f523a8a3e6c7a91d41074e0e987d88347068c3ec41f39b9207ca3c6cd630f99017e4e7805e8b27164c59546558caa2c72306c60d16450ffe1ff8b2486270c4c59546e18f661b8235fc6f30f190ee61dc8b24890723ec35f41fd83fa120a438c2090c263b1a36fc6df1e9d202e79c8b290d0a202a27bc9c509ed1dee3bd8482906b021c05d480990123d3240fca5f1e9d206e27d8ecb103d1c6e6d685a889eb3adc27a46cf9b1e1e821cbc39707c11256318866309f6399431f8e7b0d9e1ea438d41dd892a0772402c5d510091b4631f86d08c130dfc30141fd83fa0dc430443c58cd20f123f1c0991e5a3d147a08f551ea20cce24083328317062c11247059cf21f8a277c7051069059e66c8cd702ce055a199c34b08c605b42778205066607aa405c3451e4a202a288c871090511867a68f4f068a144c28884608e8f3d143a386451e5a3c941e9881a90f3146c04c874690eb19b47a245918bfe1642438c8430c1121be7228e5909ba04a2436ce6110a921ae1b88dac90d315f410848679d7a3afc211c42308562cd20f6c2a103d921866e381f290bf35843e6477d87021df242dc76f0429101e1da840690ab39dc3f1485396562b4c410854c909f020c11a484d99b2335c0ab898902cf059c2b14397872e1dba425c48506fd1d2e4d885ce8e930e0418e44539e4a1d343d48ea11d523ad431b84fb1e722ca43a4874b0fc63af475f842d08a621264c7838e901320247a7484786fe3612219c22d08660f82422ca07140a251a421c37f0c091c5e75e8ebf085a1c5a420c4ef066520362ea880c907f393c7304717931e1c5a41ec605039d20ee73088399d6220de73b88358fc63a72419c7490fc502f61b780bc90630be41c0837a88a73aa4751882688233ac421b440d8822103417c8452905b370c0ee482b86fe36146cb482999562c7458f8cc10eca07f2413ceb50c6e198427d881f8a3618fc04c8f4510373d54396c4810e59206611d83e1046a0be41bd481796561d8c16148158b722cd202ac05300a9204e17f82dc90231d5c235480f8e0a1f8a406c47d0ddd18063008482901718fc04c86d18da21b3a404c5110a26052a345c2950d15192674f8eb10df61924763445f88be051a403c6970259183e12b86ee8c1b22842648bcf0a49151630684dd0c1d04a6305860e824b04a4092894e89cf2cac569854481bf16cc3ad40dd81be03741ac424d9b4609346d2419b8336080475484db09cd201635e84548fff2b8c2aa457182f215c232ac6550ea2175a389c8d50e25047627c8b21029a199c08e459796521e3c53385968b4329942d047059cb2391426e87048ffb26d42c84787885a052c213cebd084e3afa3a4ce591c9e39843a447779d7a3afc216878707a11c762f085d5083911c62388777055d171e2e3871c8e7f183430747259d7a108c75f46df94be298c59b467991921c92324c3471d29117e12b845e8c2f2ca479c8f410c9117b630b83328b3f156c3ad451d8b3e169459a43ff8db2273c2b543b9922e273c2c5433d8b822b3425f422b8e7e0ee41ff4223877217b210ec73f1ad6147419e419b8e7e14746b5867904461b7c0cd822b043a3b5a3a3c3b90e8d057639f83b902b91d2e1dc873f0e95070e6b5851d03851b3e1dc86ce8c1f1cfc30741ab9ad6147433c81aa892b14746b584948c5f1cfc31743418e7e0d02306c51d1ad618320fec51d1ad607f2103c51d1ad6081a100c73f1ad6147433c8200830314740c046018a3a35ac300477b8a3a35ac3bd41f18a3a35ac0f840fb8a3a03ea1bfcd6b06fd187e6b5861e801735ac0058d771b1905b61dc816c86670ee419947e38e7e3a323eccd6b1ae91f366b58d728f531cfc74747818b8216ac2a64777938e0d623a2c1870ae1) (ReplayFast.packedGroup 6 0x22d416a83e116e20a8411686af0142052c27e804d0fd20ddc0f183eb0eb6024c198c5b305a50b5635e81e111710a5640480db052a1bfa167c69d0e410a262968058837322843604047808e2c7a064c429124622da058cb250f5a1eac0cc82d4808f11cc2ae865f0aba11cc0648b1d0772011c04e81c1037202c422f88bd01422acc2ea861d116a10ca120c82306a506860bc83ca831326c41dd85ce81930324239855d0cbd05ce437861081932c7c06481bd013a1504247817f164a05cc379887b0a4a07a44548381070e0e0c06181b9038211cc2ae85370bea17bc20585770a3a117c12080a103120a2411741738de615042478381070e06f40b982990a4a07a440241738b560d42064c04703822c9458f86f3136211cc4578ab306d5011e2398b25008e2c7419881228123024425f4047808e2c7a03fc4ab01920f2a023cb2508e61bcc023807f0245011e59286f3078e17ec2c088a103d211cc04e855d0b56011c2398b250de60f1c2fd858102e616ac0f485ef0bea068404e81c102fe147c1ea80b7097e05f4282845f115e054412e835303060b3a023c3e90de626c419c83f3085201a402383f687e70ce42ea89b10de622dc49180470a0201d4228873910090fa61a885410f2e0f52167c9ef059d0f1e2ae83f2834311cc0d0817f02450b565928b1d10fe0b820d0cb1f034221ec23982d50ab1068658f83c70bf62c941d18b1d034216ac239809d0ab21bcc25982990b0207a41a889b10a0a277c45788b70382013421480690fc60f9a1e3c1a108e615741f489df0a6e12b424841a1963e15740d084730a8e1dcc3b38b2507462c742f785f514fe16ac04e8559053202da1d1c88111490cc637283a28343068458f40b7891e02dc1e5833f02f6213a0d0c5ab08e602741e384070bf62c942ac8299110221dc58e835111a226c428281a112460644198886902fa285a203c55d07e50686592809d0b5617ec2ac829911022c7437983510cee11cc0b985810966068445b88af124a01a40e0804d07ef1f8c28043f3869a16ac23981c1037216721f4c4730d650f1e2398acd078e2b342d58473013a0a644408b1d07d217ec59286f3096607dc0f4817306a226c419c81a1124a102c45b80470a02070403487e287d32b3423986b2878f15642fd86b286a314b42a0848f070e0e0402c41a183d22c94379855d0ca60d4420581830382068216ac5fb0d8909561f0814b013620620f0c38103c107b61a0863082eb29f427b40c38a7a02e61c2848e816f0e041c3825480bf363c3d087ed06fe183438640478baa2e8c023804d00be0bfc17c880507c22dc411686af0142052c343845e80bf0134023850108a2173c2ea8b250bde2e8c2fa855d080e133c22f81b9031e19d41e381ed0d5e05d4061814b00be02dc05c838b0af61dbc16a439187c20e443b74339922e230a161c88311950a26121823484ab095412841e185f20df20efc70f0e4502ae3f987c8813b0c8404e8b1e814f2cac40e82c2813b027423c80a716562c9449184e703be127c25182eb0155077e6c78371014e2cac592809d08f2248c2738d7b0c3e188c3798ed31f0e15746dc846d093212941778f391e9a3c9474a81df014e027423c82eb0946127c5958b251246139c2ae88b507c20f2a0efcb1d11020ee409d89b5077e1c8c32a8ea9116a3d7430d87170346361c46083c90fda2184416820b0cd6206c72284df03c20d4a055c2a70d7a157445a80ab08aa052c1c283830bb6172c14480628157157445a82db07c2052c026821300f613f2051c5db03bd027658f8b25014e2cac491855d01562c742c583f3116a0f8404e8b830f2e236c0f281d7024502762ae80a716562c9449180ab163a22d42c583f307c2187416d83730672028c3cb88d511b61af40a58455024614dc2ed83f704b2027403d83e890331c74116468b96562074201cad3114d0fa6066833e81572c9437980a7165615741f4881d116a02ac0268b8302e60bac1728797028e0f8403e833f05320a3429281e903ca075c32f40ab8aba029c59583e9116a207405582db06720e141c1879701be0a9c05940df87c21af40a584550106176c2e5868b067d02ce59286f303d20ad415085cd053202cc2dc80de87d32c9437980a71656248c282855d114e17045698b8305d61e5c1ea80b38aba14b445a805987c201640a5409d8d7a0bac45a82db06e6206422a814b070a0e0c2e5840300f62cd4059809d067d02ce05086bd116a0dcc40c80b302960fa403d80ba8e0721b41ab8f39104d15fe440857e8dbb2204381457f8dba15fa0f7c1ef0295236e0f482a70fcd234e11c88d291ab2cac3b988a891a708ec05f48cb9382232a466c20910723b1a40dce4d0f76399c3e686291d6a18bc31b881a85532cac48d82a891972b242b247e791021b5c2e64653877603dc3f3873b0ca5230e59289cf0de61402459c17f069909660e088b284ab096412a814a918334cc387468782ea1a1a45fcf5d090122f62d58473116d02c60e081b904ad02ae05580b106f1068602681a080b3020c02c419d833a0522053c0a708e522ee4db84670a5a02fa053c0a717060c842ae85ab02e6102c0e08532916f175416648b18532220408043f3815602c41f944019b061004416470f89a6217c387878c915f16ac0b9840b8baa102a053c0a708e51f8e228804e8ecf))) (q (ReplayFast.packedGroup 6 0x6dc0bc8674811b05fc297408b9a862c8469984ff109501ee2af87d480df17a4163814880bf17ec5918b25163e1bcc1b8818f00de34cc0d281a3198203ec3878d890792002c3108db910c2082c6c782a10b1e15f42c28ed30bea2e8c72c82511d2a01ec19081e31642350c58e8cad09fe1e9435f8485021a0dfc02f84b31af602b441688251046393c419866b06a61eec73387d91d3a391443786291d6e137430983410c6e3b3437d851b0412089c336808b0bf62c8c5928b1f00f62c8435f81e3163a15f4296822d164a26dc2fd8b23163e1bcc03d8b210f4a12cc411882506a60c840c78235029615041b082ea81170f9c22889cf1eba022c553868100fa1d6426b82f10606053c22f408b8efe085411a8237047a022c00d815703363cbc7a386450452155c18284ce8117052c206808b011908b659285fb16462c7c379807b16421e9435f84b3104620941a981e3163a04342be801b1175063e00f80170bf62c8c5928b1f0de6063c40e83cf0b022c840f48804831f007c00e80170bf62c8c5928b1f0afa16140c7823b013608b20c7cb210f4a0cd407f8b1d05320162037cb1f0b0a01bc1a8806f0bf62c8c5928b1f0de6161411d8375103a0f3c2c08b2103d2063c118437580de08ec2be83cb00d61aaa1a8cb1d066a2c840c786ae84f3208c13c433383ba20b2188c63f0f350ad6764820884a30a842be85fb16462c942f785f5056a2074412882300f62c843d282510bf6078c58f4251963a022458f810d03120c8410a840504a2110405742b58bf60ad42c08b23163e22840238b20856b17ec5918b250de62c7a150c92316490a5e4918acd136a0f62129c2390476094c1cc83a102950a56491858a851f0e2c3b74255925e1e2a120c92307d908a679c8f2f1e82185c7ab8332809f013c59540c992460324595420783760a3a102c183045107e658e86a1136a0aba0fac053036907be17783da83c72c8c1cf807b16410776391861b1a9a217c36741d79b1e1dea0e9c6df1e9907361ba8b8f06f504e649286a681bf02042b640cd9aae356427f8b2103ea07ba059cb2b15da1ee2058c6e5164902b66bd8d8f06e220f204ecf3b0e5a2ca2049c7230c36353442f848506fe180c6bd820706e216a2023c321008d01ee1908046809f174c1664047808e013c03d8479014e2c9203dc0471656013c282868b12462c9203acb1d1386196c2c4404f963e011c5958b25124602742ae807b02fe1e9445980b308f22e7405688630be609ac2fc86890f02024c0598479008e157403d88b3015a09d435e8b2b164a248c431878104d61eac3d2817f0de602c44d8850106a601d4228815100b213f400f804e812702dc58e861d0125013e026804e815b02cc023846d16520dc46bd861f1b1e188c79c807b0f4a3d742ae88b30f5a05fc5e58b250de62cac4918ed31f0e02746dc80ad104a0c0c1208e451cb222d426e82050c5603341b88d7b0c3e363c3118e45040a137472c862b0aba22d45ce8b25091e030c1c1838107c2037c66080fb0c36068c6c388c107921fb4430882d0cc639343dd886d0c5e04e4265803909fa01f4050822d0b960a8433e4139973a123c1c180c30aba22d41c080df056a0f842368f3908f22cac59289231da63e1c2e783e7023e11444e78ea90272170456683511e4a0a5c14a8826827315543ac85e1067e0a5c04940cd963a19541dc861d0e46118475481e10c360f840d18d8711820f243f68861105a198c72687bb10da18bc4138f25094e128438e821705aa033415a8092815b36e459286f30b02011c03d80b308f22cac49181cd09ba011c59580b308da2ca423c844915da3aa459289230bbe3c942a68ac915c62ba4379807b179619fc1b88d7b0c3e363c3118f390f4a35147ae87ab02fe3b4c7c3855d044226c4280890712020d4c03a89cb0e561cd439d8e5902a207e46608cd9074a19bc27e81d301f632b44a1804d1b0e186c0c086a91d2a078c6cd8d4d0f1a180c30280ad0ee207cc41681cf0af2082c3358e4f0832118409c41cd979619fc3448b9d013a15740e6855d116a123c06183830702037a0e6cb1d0c3a0b5209cc62b0f760d0441340b380f605fc091407b964a1bcc0238b2b124615740e6847908da2e7403d80b3039a11e40238b250de62cac491855d136214041b584510cee1a2416a40b3839a2e7404e848f018602ca03dcb1d027626d4188861d11b6078445a83e1027206f435e82d5029617842aa85c10a6209ac13d82150d0201ec18086f709f904e645a8b2b12462c7430e81e107c227444e588db11021bcc2f183a30fce1cac16a81e50bae17840c1864f0aaa0c0c5648ac50242199459b81390b45042603e8108839b15742a08773008e2cac5928923078e2c7472c89b507aa13741b88d8f1af632ac391861b0346361c6cd8db10c3e188c72286270c56157445a861d03c20f8446d86990de6220432a84eb07723aa43b285051da63e1c6dc839f10c235147ae865f0cc6079435e8cc11a6639940e681d704aa070c4608e7b1aae3c94301862f03ba393438143d5963a0c444408b250de604fc1b5872b0db90f1e04e83c70a82030c24780b3870e0e0c1c080b3054e037a059c0b301bd0f1e2828b250de6011c5958923013a15744d8850106d6114445383d50b8215040f088b5067a05ec02c42a1852e0cfa049c55d03c2) (q (ReplayFast.packedGroup 6 0x36ec1f483a7034e1654430408b81161c8c30d81a31b72160c4608586886b188421a408b998203ec30d81a311820e9c045802d1b76069c2ca886081172c9466080fb163e1afc0454587834e1654430408b9b76186c0d18d330e1e0e9c0d388610b0e022c15381bd050907ce1f480fb0c3613641d3808b0b0e082c36781f2886b10d40d345959b120f222c7cd8f06e2188a2c4c0fb0c35161e6c48d8509890ba66c7837105d106a669981a50346330407d870f074e36241e48626832b06540d4458585d6123a2c1cd8f00160dc4311458183460e9e0058d890c4105c61d3817085f72ca423682fa8aff17042d583ce89931ec4264457d973a016c27e457b82c2202202dc2ef00b515de58f86f3164915ce30986fa8adb2c842df84ac8acb007c00b828d07c2020c19f456190ca0daa237cb1d0cb619ea203c23b0836101a186c05f06190e361c6837c809f2cac2d5846f009d15663828e590c151536591839f0a8f011c590453d965616ac2e844df89be1f22285c4d91a660692263c321037a142a053cb2b014e2fa426341af9652063427981ae8a73208c45086dc89c72874271453781121012244c619091217b40b64505808e141229acebd130a3afa299ce5909ba18aa278cd3309e114be0f283e10a3b0e3414744f791f61b82278c70f01f6330226ccb211a8613fc23f443587922182166c43517460b3226ac32d02750fbe49c83ee8933005c00f8060892f1fbc023825e85f72ca417d84f1045112363148e591cc91216391848489070bc44a6447f9a9a217a192cf4d09310c1e18382f685bb0c9416e44198f262c8a20ac5bd0a590c9e193805a84e7253c0e584188207008400d82728097040c26a804a81fb1a0407e43eb8ffa2c72198c29b05562cd2069c0d30ede0cc2187c3210a390ba66cd8db085c7227c4558b3684b72cac594847f164617ec17181c5038e096a171cb290aae2cac59185fb165211fc24642959b1e35ec1b8860084f7195434c814c84ef2c944db892307cd0176592892300b909ce15e82e90e9109a614a8b248457113459a417185fe0b8a038ce590cd63994314874d06821f3475a863709f618fc765851b01323d147aa8481069607ec42084631ea23d0479682091d8e01c475841699cb205c431540a99656208c05940719c9a21b474e405187020e1c030402d805a13dc23a84770c4900b6038852f10b2218c75484f704f609dc0b48269005a05440628051163a2c9458f8cc10e46186c0d1800b118236243108273103a208c6c783c906e21fb40f9820b045626ec26c83bb05b215cc2418651015109ce2398b2a805b13dc239802c8457088c7928d7b163a1d947698cab1c8a198c7ae847308da3e1c79c822b1da6126c6998f4d038618142d48e4d0f76399c3148894845708443da84971d2a3d3472c84e504560fac30342238942129c10840a98e52161a016c52f165620746bd861f1b1e0dc4311882510463e1c75484f704f609dc0b48b251da6105430d81a31b0e366c6d88b1f19823d7423a846d08ee13f41fc802d029e2c74655834d05b21d9426c8e591c8a230426e855d0c4e1fb43158b211a860fac0f984ff0c0a198c2d48e651c9a1d34436862f0fb23ad431b86610a36089c11182090c9221bc699860080e32c7c13984f70a5e02a4594886310ba11e413d827702d209a4299881d10461af40bd82391642079410b833f030601c42e08b9f0b7a1a04028802d06da16fc18783c50fea0c0c3b5855515d22b8c59282a509ad14ce27b8473165514c60bd87788153008400c844e805b02a401681468a5f09dc13d84f708ea11dc1fc8b1f163a06e42728b2089ef0c8427b44958682125228fc0890a0514762a0873c8a1715042ae8538853b0d844e3850a83e30a740f8450b86ba17fc24785868a0b06e4590440b8566102a27bc27704f6149a274c2430175139e59088a1061616fa0bbc1770e891396190862c8923093424844df97961f0a25fc9230bbd0eb623c89df075912b64508b1e88fb11f40a3825709570b9440942f382fa0bca03acb1d0d9622443508bbb00e912a632d871e8923035c0018249029511c62e085ab12460d4222fcb210cce1fcc12f437f922a200c1bf4207818e00e41034433925e102a025c78300961ac2149c2930b2910664a485f70d020402206c6a30295102e57683c717a215821a7c34f0559101e04d883487ef0bdc2af853287e72cac23985fb0d6507fe0ff80ba853b17fc14e42d3847a142c16943ef8d1e1ab429a43ed96520c1432e43eb8e46022a0fbc5bd03ed0d6638882f106b1019e190806687d3068c69981a483e311c458e41dd83e20772103c011040d0cce0f883328313062459243db8afe2c8a03fc4a900fd0f664548b2281870c84061433986722c920dcc6d703710f5645b8b2a836f06dc59143cf957e2caa13cc7b104f10b0e54182c282eb225c0ba43c78b062caa1d2c01b002e03321d1c021003a03320ecc18303b2170a1b9c2f10f7d010e1be804306e50e862a08048873315043b9438b8a12097a150ca7d158e0a821bfca890b610dee2a0813086ef0bc43ac42258df608921bacad715b62cda1a8c8a716550a8644b856484a3005c00c838707de00c41bb422d963a01141444229965213a45b984e483ef021c10941e38ede085a0dbc525179e07da0cdc4510a01063e2a08800815b) (ReplayFast.packedGroup 6 0x15fc2d8848f096203e2038c387163e228459283230dca02a409d89230c3a01744da84d5009e01c4133836d0f4a06e4023855101ed01c61c383a50006150472280a9164a0c8c58f83b91d522284372813b124618744da84d51d2a35ec30f8371005a3b4c02787d1050e350c0bf83e91a6618840dc81a51b1e0ba426c86271b063d7412986051b2e3ce407b855f0ee60b6c12880530f96125c25284a3093e0c941e88f2501f201c4414871a81bf150458f88a1164a0c8c491861d136a1b9426a802d009e037c26e8e45164a0c8c37280a900ba2c7c4e889cb114226d449184d51d2a00b402785e10baa048414c828d04ce1a6c1b6833b0aaa1e940238ac9158a04742738005030608ca090c323164a248c38e8f250bba3ce42ea8f8707723aa44508e591af6187c76987d1050e05fc1f48d330c42117c0d282e90e2e118426c86271b0618ac7ae86050929037e09088a1136a1b9414c828d04ce1a6c1b687a5008e037c1f141218fa20a1c0bf888107c6001416f81e10bfe157c13e41038c3e163c6c78e4505320a3434d8d33034e175c27580470346360c1e48d430c0a365c31384851eba18b403840f7904a0bdc1c9805306060acc0398121023e2a7418d85f7022a04cc0ca40df800a0472054c321163e163401680b301be2c9419180a90a8211f416c814f026102a66bd824b1a860fa408d8b250646013c1748d8f0c3e1884016858d01661dd406f80f706da02a47548f870b7a1b941b88ed309ba1504177847d110213fc3d281b908be209472c8f5d0a160f0c18c837b083e360c2be8f3900d239143028d9708c234cc31387e50a66121445188430e363934730815d1e4a129c24e810307c2084c10c868104c607c418387290b150de6592893709ee0c0c0dc424b8b1a00b405987750aba0d3206fc58d005a02cc3ba8b210aba0d32054c58d005a02cc3ba833b0152139459040b381420eac06f40a9964a0c8c497804f15da046c2c686e5005a02cc05488250bb2107c3ba836d0a820bbc125826306f22c9405289cf163d0de63be83a107c2113c0f281830b322364181814f0261092e2de8531163e01444e780a5031d08be04d85cb049608ba17dcf2d1e8a1c547a08f5109110b7e1c082eb06b90b3e029830685732c7436b840e845304b434b822884fb13e408e8421059d08a61dd8713029106be09681af15920cba0d7c7eb025e25320cacb2111421e9408e40f783d2228413e40e796421e94073879104f2208c2df87bd0985013e0278253165101a60e3803680cb26ec1ff404f864201a45958b29060a11b4114806507fa155c1f685dd035e0ae45948b23032a2c7c59286f308a201a407b8bdb07ce249c02742b98a8208d41bc80410f960b2425782b8832b2ca4182846d045201941fe8557008503de5918b250de603da034cb1f164a0c8459189231652155c2ee830508da08a403283fd035e1bcc021845103360f9c4db82350d6200c416d4065965217740ca8b210aae0bec182801701362c9458f839916462284379806912461e942e6860d05320744032846508120f9a034cb1f164a0e6459186f3165217740ca8b2108da2cac59187a505be1834034804e85bf177416f43999652094e236855706420e62084c1c70129039658e828d0211038e07180e5104a0f6a057c253015d19462d988148c5f11b418a44c98992217c3c68741090906ee0dd828d0d7118b6421871a816f159414682930a5a02dc11a82eb0d6200ec14445b18a8215942bf852d046a161405f43c596421fd41e285b0819b073c06688428c53082430b46258c120dc43e34623963e33043b281808c3734cc07d46178cda1d1a1c6c2f907190f1650d8a230b7d08a6594855704510c0653f86d4852f2a2409bca770b61023e49185b5159a166c2a0832d0d7e1e9411c823b046a023c247813705d626dc4694137821a1d641e2408f808e166c2a088a10f4a248c3798b1d136a22041cf8175017a12842de84b90afe1dcc047829d0aae04dc59486b50e520f9a05ecb1d02ea0e7c44089b50a821afc37980bd052e129425d821104d6099c29340bd853a0d742ff83010d02185c1cf88810f4a09ac3b481c90fea02f45944617844608443b982f30abe155c53b85a706de2ca21e2c48f097212ec108439396421ecc1e24391851e0e4c1f0428f851e0e422a8cb210da622842a8460b8a720f22254c8910951181e24288428adf08fc2b74355966a1dbc1aa46059b1e0dc46cb8886832b0654594460392462cac2d580c88bbf11cc190852681f703ec42f878d0e8222222edc58909b1175e69984ff113910d630f84348ba739f43e645d19cfa1f622e1ce7d0c5d16a673d87d8891b19ac24645a38cd6399a2cac6630919161e3318e6687d30fa46c3458387d23622005c3e90015068e0d18d868a73068c6c444d38346002a0e1c1c31b09132639184d2834f1c8c30d40fb81f6134a069ca7f034d033e06780d284f71bcc13d447d8f5614e2205c40b16550b26164847c83bb077444944bf8f4a226c43b8872861b1324591411b861a046a24cc01d09310fbe37683ee89570c7c25542d38b660b4a191c7e11655081e1918206886712fc59543a788662caa166c73316550ae659585d5076a0b32081c2f9020506662f48199057205220d3c7890d0a23445708a168117022c5908047034e230407d8cc0834f))))) (q (q (q (ReplayFast.packedGroup 6 0x13621c8810806b008c0228b77005a197c05984fc80470114035832b00c600b4034826b0b7a14c40308023006a014416d403580d62c740228b77005a0cac03185bd00d209ac2988061004600d42ff8005164a1bcc027855f0a2e1574026855d164201140358b1d164a17ec59589bb06f215840dc404d8efa26dc440867b0329008e58e832b029e01340118b2100e22c9437980450bf62cac4dd83b7060606e2038c54105bd01ae0228063005a0cac034826b0b7a14c403082ed05f2001459286f30bf62cac2f985f9009e14dc4918089067e08dc035800d040d01ae0c980230f32066c0358b210f4a228404486f30abe145c2a7843b02021c2445884cb04f901ae165838d051d018e02285fb1656207402780a7164901160228323164a01ac0318477015a2c8435f8b1e80c70c8c40e804f00c6029a035c04506462074592802d00d62c742828b1e80d7004400681bb16421afc58f406388e61754307404580c62c740278b250646248c02289b10ac211c4296802d051a1f4459085650642150411a8071000a0be4175806b050e07140e3834f016e1bcc58f40b7964a26c44918221099e241c48289030a4616741a8833d02fa0aec26f83530a121a442f58111073501c6190804f164a0c8c4918045136215842388063163a0b0c016828d0fa22c843d28b1f0de622842e78501033612fc4808905139601c4137833b06da149c2398449078a0cba038cb1d051a0a2401d852d0aca08d42a083210fa20a1c0e28071163a00ec19080690a8210f422280a909fa051c3b982ff0abe156c2a781cd0ede0b3a038c363045a0b9435b406b964a248c4d8856116421e940f4826f163e0db4379811d0d06039c1a94045963e15041908b250646018c58e8565051a00b4027806b005a018c58e828d0fa22c8402783230f4a228422f8b250de635ec65681a7034613641e4861f0c420dc46c184ff1a8634cc2428609110e082c72285950a820c8426e8ed31b1e396442187e50e36228c726880f1cc2174405b81c5038e09bc1a78071021216ac7c385c11d2a248c58e828d195a0dc46bd82f105d60b9425c877500fa07441ca801900760114019815704e609dc3698cc112ae18047ae84528213123c1c3838107c207440f2807d030613f40a380010606023c1c94071838e07141a78e950a820c842b2828d06e235ec7698b250a5a08d424782eb05ca02fc0ab877504ee01f44e7810904223d741298cc11f0e12ec03840b78a820c84491828d0fa22c842b2828706760db414d82ab09f20f4431980b70a820c842e085b30b5616f42dc83c71f0e3a543ad8ea91d3a123c75a8eb1093e12bc25c8ecb1d8e0c3c7a68f250a36080c1048f39013218fc17d40b78a5a02dc11a843d088a123c1a685270a9e128c1aa406b88e214b411a848f05d60b9414480bf00d200ec21e8445015213f40a387750ae201ac143821b0795040e1c08584817b1594146852d00b208d42c240a9963a0a3403e80e5067e00cc09582da811f157c3b940718c02114a031c121164a0c8c49189b5163e018c2b081b880c72c9419189230c3a1b9426a802d0a82018c03880a1011e01a41c380df0261023e6bd861f00c601c46608589034618845af80a10a82137472280a9164a0c8c58f83b91d52228472c89b50dca135474a8ed3009e22043d281b9008e117c26c82e90e2e360c31386050c561f941a088850c623ad4765851b044e023c0e3877509fa00043b983030abe193c1c9827d030600143a9408f84a63ce47ae87a5008e228422f81b909fe22044da89231d2a1b941b8802d06da0a1c19d85df0a4e13e414681031f0e13f415c827b1e4a053c40588cf159a0c0c0928acd0d7e248c379859b0b6a0cb42a0808f017a2b3449185b5065a166c2a0808f00021afc3d286f3021a04cc25d84b90d7e023c1e54133891e0e041c3838902660e1c1c085410aca0cfc144823500fa1d642508775099605dc276413381fe178c441833f05121d6404187cf094215fc4d682350bc204f420b8ae9065e0c2c14b40bd963a26d41cf8175017a12842de857f0ee6251c2f0855f0aae1a0418b833f0306098c11840bd826602f41c4815d0eaa157c2ab85a716522ba4571836f061604da0aec773094e085c1358267069904ce58e8515073e1a0410a821304d6099c25385268243011c59040df85fe0b943e581cc80c7150426e8e4501522c941918b1f07723aa4372805d1396228472c89b51246135474a8d7b0c3e3b4c02782a704c609bc66083e90bb618846c183c90c4e18ac1a08063074a000c72c84dd1af6187c1538d4307d218847228cc10bb60f24313862b0682360c137836d07723aa445083711da61e946c7860509f2365c3f283d1110a18c47ae85df04a63ad47c38f391d96146c113861704123b1c7588e9d101e1c6c4218d331111018e44087a508be181438b84610fca18c44428f5d0bbe149c1298eb51f0e3ce4765851b044e1b4404c8f250942129425382a1083a14c403186b5046a1ca414e40718a82137472280a9164a0c8c58f83b91d5239644da89230dca135474a8d7b0c3e0dc40168ed3009e037c0018017074a0e1c038878f040a0f442c785e10baa177438e8f871e723c9408187d107d234cc17481a50c4e13643158d8306823d7430286310fca13ec4428eb51d96146c04c86d11e9a3d3c04b8a190572) (q (ReplayFast.packedGroup 6 0x1742084c88b022d0406726802281ef211c08040bd908e1822011c5a3004502b626e8750815321047ae8462813b111c235404b9b7600b46dc402f8bc20f9422a402b8b7a07ba014c3fd0c5d009e0e381c116422c8c256809d08e616ac056804f038e34cc01581c10052009c017817f0096071c59186f3163d012e7ae86031642069426c8d43034a14e41e4800b0c4236e4430820b1c8a16542a08f2509fe2c8c24287d7036e14940848b1d1af614b414c888310ee0f5c0548e4d0242012c1238e950b4601744db888510da0f9c7698e9d08a202f44378eb7066e2c7c16b89cf13a2272c79c81d3062102b60568d7b038e34cc0e08b211a86121427f8db9024226c40e38db903822c8469981a509b214e41e488611a86002c310820b02fe1214084848d013a11cc5918029005e393c2d1805d163e1bcc2598ed30672180c1b58f5d1f1203dc229811b1d2904866c783710a2102b60e381c1164205fc0568b1e822f1374442411186e21002084c4ff108e36e46c781019b2e03e61b887c681ef2c8c37981b50a7a10a40cd40e78ae6082206fc917054502760bf81c703822c8404e80ff163d02760e38b23165634cc0d281c109b214e459084ff1b72350c0158029004e00bc0a7817f10f635ec6c183c9086a12144308625091a040418188571b1e0dc442181cf1c9e168c02e83d701be2cac181893707ae393c14c89e7159a23241e7827312ba3aa45958303126e279c1eb8acd079e232474a885710a2208c4128881163a21dc4418f871da60d4c72284870ab2174c75a86370cc2146c11380e711621d644d68ed31d5221bc324820901ee3d7404e40df81f23a540d284d90a7235ec1e48861086a360c59084ff1a861214312848d16560dc46c78843039e393c2d1805d0606208c4128f2506e235ec2428843039e393c7c38e59106602f47308e9d0ba23adc06f8b2b118a095402740df90de3d7476980de81f303e44d883b681f33aa47928e951c8a121c2ac85d31d6a18dc33082031d2a3a747c38e951da621bc07c4101838e0704590817f09662c7a07ccf5d01bd03de590832f151229dc1e283890d61039e7698ea904ee11441ab886f1eba2ca479c86490c51037e79285730c2608247668f2d10f102f67278e591066398474e85d11d6e18dc1018ecb1d9a02de26d8ea91d6102b659186f30c1902a600f801d002e0a6443d888100b22c72053ce4d0b0d025e11a822f0eb5024e727848680e30a44057406b87561f12031cb2305a22ddc2a140619d52192202ec01b0b850136279818d09c1011627f8889108500de11c87dc8047174c00dce591cc1000e59182a7018a0a12000c04516ee00b40268321000200dc1c3801b0032005c2a085fb1132013c345827504d617cc2fc804716421e940308023008e2c840228b77005a01341908001006e0e1c2a085fb1132013c3458b2b04d62c9437289b50276017430e8b1f0372228412980630abe153c29080f70006060c050857101be051a001c04d09ba008c74a80451cb239145928047164217ec5958899009e1a2c6bd83e905d217e42f98275064200041c3861d1982176c6c186050fca221430f86210c4e18ac1a08b1f07723aa475a86370dca06e41298f391eba228409d89b50f4a006c00c801700063e1c76984f901ee0f440c182051d96079438e851b0ede3c9411380991e8a1914323816d0bda12047aa8097057210f405f406391021b940238b210f4a0e1c2a083210cbe0b6c12880530f96097c251849f01f20844340806a80c32c7458f803b017e123c450843d05ca02a427e81470ae205e40c183f700a60b6c2af854f0ada1dbc1aa87f70e0d00060008b1d01260114011889900022c7430e85fb1656013c592868b009a0c842a0806100ba04ec135885910ba218c1298b1d136a0c840278047164201c40298b1f10621ca403181d080e3125c12f87f300d61a0434e80708127141458f40718f2a0742035c7f50fe2209458e89b5055e0fac09a864f06060acc08f81af0736045c28440638d021452000c04f164a01142fd8b2b00462264345804d06421504030827504d62ddc0818565017a0f840a581d1008e1704238868100fa2c8442e886303ca060c0c38063039626b44d9806b00a62c7c0c986690002051a035c54106420fdc35a84790b61018e2ba84d70606053c08384fd07ed0006000830280c321943728471017a2c72026c0450bf6008c44c804f0d163a547c38b2b04ea09ac2f985f9164a26c42b0843306a211c45648ac50a6201342b28061164a011c5908f5d1af634cc0d281a309b20f246c187a509fe350c4d8856106e23b4c00d8b1f02ae1bcc1de81b911420c840cd85011cb232b44e589d1090a3304185860903e6024c12f888702d2222c0fa8341052a114a030c14b00c21bcc58f406185f2011c592804f0642066c2808b1f16421e9445089cb13a20c2c12f85c500a6060c29781cc809b013c02285fb165622643458b2513621584238826b163a0b8459286e50d021a54108835302fa09e42a3402380462c7a01ac541031e032c4db8590804700d42ae80450a42153c5c7851700462c94379858d0bf62cac1358b770be617e4016806105de00b442c881d0bb2051c2de817902ee140c28f8499043208d43408b1d046e1dbc0f88197088e0132030c06116421bcc361851f03722c72030c0b30559) (ReplayFast.packedGroup 6 0x11cc36c8ed31e723c940288e4f1066006c133840f03ed01466dd820c806f13fc304871b1b1e210a012cb1d00462c7c0128b25139e24bc19086d90b7a00dc14c84990a6208d4052818e806f02c401b80011b7500de58e802316522c7c59286d900562e7419080371956069c6bd81a304ba0f240e08e450c4e2c8427f8d831a86012c30482750b2a39342d1805d1eba11cc3b28ed31e723c94028801b043a3a7c699886f072e3302012c1a71af6068c12e83c9038239143138b21163a008c05884ff1b06350c01584770096182413a859505de0c845ce8473164a2c7c36c8ed31e722ca479280011b76189472685a300ba3d74028823f04f600dc1d083871a66009406540519c8a393426e8855041a121a025cd33090900de1778f4d1e9e07dc2898a6514ce03a4089402b963a2c9458f8b21004602c427f8f39165235ec12e8d83034e068c1e48d43009600046dd8e591a6610d443084850a6618944458277006e24bc032832d00a2008c05882990055014658f8b1d009639646bd825d1b062c8401180b109fe2c940008dbb1a862ca469984850c4a196c79c81a703460f2443084350a66222c13b8037125e0194131842e806f39644458d331eba3aa408d83470c6200dc14c8321005716342de8541085e06b4293877302f2071c3ba855b0a9e01ac0408215046e1dbc0cb8439005500de1a38485163a196c59289bb0db23b4c2de8f251af6195c09f846f05ea1d5c1a28681080e081c01b82470dd216a409088328097008c05885bd06421504217817900960a6424c81ad02b210e42938773038e156c2a7876f067e0204156404b804610bc0be82ef0a820c542de8091164202c45948321011e2c740468d33164a2c7c36c845b0166012c576812706761dcc132855b0a9e126402881ad02b200d421c868110b5012e65581a71af6068c12e83c9038239143138b21163a008c27f8d831a86121430482750b2a012c3128e4d0b46017426e8b1f0eca0dc4769811b1982075c243885503aa391472685a31d3e3d740ae40b3804602c42a0858d01661dd41e140259c8a39342d18439163a22046dd8299035a13743b28ed30b7a3c946bd8cab023633040eb848710aa0a1401282ad0102101410a8237051e115c06d8331050d0a3e7ae823e850f156c05142858692071c13e41d59b1e075213ec0b30559049e2cb81130fd604bc0934113829a10840b08235053902c60e48323004602c423985ae81633ce459481a71af6068c12e83c91b72218421a8b1d00462c8c0588f251b062c843d288811b1e0dc46cb87c7091a2c9476980e3077e0d4c722827d09ba0c8417785411c9a168c02e8273039e121c42a801b10de3a7c7ae821d03ee044c13d427d834e35ec0d1825d079236e443084351b062c8c5908b1d004602c43d288811b1e365c1b887c7091a2ca45928273039e393c2d1805d1da63ce47928e4509ba0c841778541085e121c0be885508b6006c7ae886f1d3e08741a2846102270e1c01a8113053907fe0a582bd03fd09ee2bd81f680470724011420d86e2363c6bd8273039d008e58e8b1f077209ec0008b251d2a069c6bd81a304ba0f246dd8861086a360c6c78d9706e21f1c24683411d5209cc0e78e4f0b46008c0e68f5d064208342d5847304fa149a106ce4f1da63a54419820c84fb11cc01381c50b3909ee58e854d163d049e59488d7024e168213ccac50ffd09ce6a18273164107566558b1d163e33040ea41bf9956188c58e414f96420f440a781be819b35ec21684270266033213bc4dd1145083679c8b291d523c94106427586e2221a139cd3309fe181a135c77703e908360b48e9d1d62083209bc1371d39099e7548169039a081a106c4fb0a36079c321820703763d347a781fb0a26299c0db8777041908ee75e8ebf085a2122101c51b1e4a18cc21b820303e107de7a6838f093608ec0fb41d58eca075210bc309092505767268f251d5205740b483471d6213ec28d843703e33c9479681f10e2a12040db821702d9098e48282f2843b0d1c10e425d834e136212ac583079108167548347040909461c383b0849706dc0b6423f9c9a05740b4820684671cbc37342058c620812118c5a50525088625d822083631bb40d8422f8bf61b1a116c383087a0d8a0cec72f0339088625b848e840b13ec102421d8c661ea4103421b9d62137441b42199a6603ea102c6e90409085e1a582138c8602641848f38841b10dc2408f2d0e2907be79681ee8413073475884fb0386081631f851b0376079c0b68f550409081e27d851b0c7e079c0dd8f5503f6081624081b684030804764821c83eb3b1c10641f38cda19020f8c66d1e8d026604c864083df02647a341e59d6e3b320e6ceb50c69070e75a8ecc8383134c310400b801618820ddcf870c8d06e67c38618836f3e1c2f641b59f12191a068cf890bd9033e06880ce835f14741c840e381c62c8a0c3c5f3030d01a61958068832b20841f74171863e05c2006c00d040d064e26481c2831b0d0431941878a7e16dc0c2c4430525060e722810482d33aa4330801b1d69057675486350c623ad41a38e950201006e00d85d0829f112c29a814e82af299c2898776829f1fe4325413d84ba0b2209bce4f10d904d672281288267369411f8da280c301841044131998207f2095c185033504962ac8e9c81ef363c07b411790aa))) (q (ReplayFast.packedGroup 6 0x1e6028801b163e0464595804f163a2b4c59286a1010226d449186d906a2135c3b1405d963a2c7c590839f01aa032c59286d900a20bbc00d88910a820c8403a86a100ba07e401a85190eae0e1c1c08383070a10fc2de8407029605ec25e80790a1a0cc206ac11916562c7c028801b0d7e2c92065ce5909ba2c8427f8cc1163a2c7c10c81a70a72350c0df80d50b02014400d80751c8a189c315811916563a5402788910a823c941908ea91b7621843f2888502662c9476986d9048201740fc84fb03560bc42ff874f01ee0d741a28105070e20dc38b8eb10dd2223421b81ef03c101863ba827e80a3014458f8b1d0a9a0002028cb2302ea2c8c1298f3900c2137472c8b1d163e1d946608cab034e086429c8d3301c636ec4308b2109fe350c199888b1b1e07f441f811700d60dc42c0820b0a66049c1a3804f07a6046475481ff01963b4c7588051086e089c43a81e080c301845918175854e157408c8b2b163e0c840278b25124607c4228871d05a901867548e591d2a2c7458f8765198232ac0d382190a7234cc0718dbb10c22c8427f8d430666042426e8d8f03fa0dc40cb8eb10386160410585331116055c0ff86110ff6089c08c8b2b164a248c5668b23009e277c0c5845d02ea02c46bd8ae904a63ce40dc81f503f614d453f806114a20c041bf878507a107fe59084ff1a862c743b28e59195621bc2a280751af5062e0278b2b13be2c740488081102d02660f38099031507ee6a18b211cb2391443782010c220e8c375826a83ef3ce412940cd819a137446641f1963a1b644da892307cd065e6998d4316422c7458f8765198232ac09288371c8a065c2548d7a83af20dc28d8eb103ad075637481050a3620dc0ea41eb886e06e20e4c63f02ba146c0e4816c81032c744da808083c307cc0c5c17d0316092a0eec4110399075e21b8227037321d4321815d037205b20eaceb1086e089c0e641d395d200220e6c8750c8605740fd81b9836e05f40c981b90e0107260e481b6823304642fd8b23008e2c8458e8119066a2c7a08cc1190046011c591411996422c942a084730642023458e811908e616ac1e083b50a8204fc3ba83c282332c8c3728881023107260f3817c8383108c3ef41bb8dd2070c06681ea8373085c792400b87d2002a05ec0bd01f1049e754834709ba049a0b9ce591d5239141b88d8f0f8e20ec7548437056a03340b940818dc602020dac3af164104960498124827f11ec1d984aa8227044c3db813e835b0c2479c870082b311645d984f881530564380816d1ea202a20d5cb1d1122195202ec05d1639065e0ee81d71c9e06aa0c9cf57117d062e7aa81b882fb3d5445f41799c9e168a0b4cf5d036905767ae81ba82b33d7430a41579146073209fc5c3039904ce1a081cc824f228c31841138b8618ca071c1930989035642384c4819f156474f40cb90aa3a7a01bc03711a5021e3b68086817f08cc59240b3806e02fa015c02b165502c613c8b2a814b0354067408181022c72048cae1124219e2043c3591291020632786c880d73aa41a386e880cb0c14021405d8d420faa009c013056d014675483470315012e2a7853b0ee500be15386bc8037006c0178253008e2c8a017cb1f163a153458f8b2500ba2cac00d8b1d04d2274436c89cb165226d4207805102760cb422883b91d52248c76981a71af6068c69984c90792012c6c18605041614cc6c78d971e723c9415386bd06e2137472c8b1d1eba15042ae80010ee622d40f082d51b7611e40a5878707c200bc5af87c70aaa222c451863109f618fc0dd816d036e12047aa81e70a361ba44428e95010e250c0ff851480c32c7436c8469166d017602e80470035017600d805d1645008e2fd802280bb0c842ae8473045d008e23984c68037008c595801b16422c7419a8b1e8057246c1e34023963e2c8458e839f000236ec1298f5d1e722c7c58e8b250db2006c13489d1139626d42078b2900a23b4c01184dd1c8a069c6bd804b034609741e486271cb218ac43087e511460ee459084ff00ba3a5444285fb1b0600ac09987c71b1e365a02ec01b0bf6008c26e8e45034e35ec02581a304ba0f243138e590c5621843f288a3163a2c7c1dc8ed31b06350c792805d1a66121202ec625101e16a47ae820480a32c741a28655111e225c0e9404b8346070201bc54106420bac1c0836080573ce45948ea91c8a3c94726880f02d23a7475882090476080a011cb1d163e2c8400d8023066a2caa011cb2100462c745918b250dca1e941df80e306a5009621282d28047094c00d80230bf62caa011cf5d163a006c0118ed300be3a546bd825d1b06069c0d183c9163e0ee472c8371000236ec21a88610a660d046c78d970f8e0424445802504e6073a012cea91d2a3ce45948f251c9e20cc74e816904123ac47a68f4f02ae080a011c01b163a2c7c65581a71af6068c12e83c9164a1b6417e80011b76218421a8533068e3aa472c876506e23d74769805f1e4a360c6a18b2109fe363c6cb87c7111609dc31884fb09ba34cc13981cf1c9e20cc66081690e7e146c03081f08037072405883f3164a35ec12e8d831a862c8458e8371163e1b640258037004a0bf46bd81a7034609741e48b21163a008c05884ff1b06350c015804b0c1209d40e0820b164a0dc401b848d163e009472c888b04ee00045948f5d1376) (q (ReplayFast.packedGroup 6 0xc8426e8ed301d60d1472c80aa80cf2c9412086d9023e04ea009c0131652094a01ece95110a021a009c03d07e6277c0068b21058e13740458e590c5613fc58f8b2512462b4c74a8dbb1da6350c1298f391a66069426c806704aa218403a80f501de004c04783d115da391475487e503da121444280f703a901d66dd800d1a66069426c83f3164a00f4033825510c206ec6c782531e72150459082c70f1213740458e590c560c8427f8b1f12463a5476980751c8a040c3f2849102ce22143e38105022620dc04a8541064205fc046847708ea0fe4146827e812b01e4437807b195a090404889b500a2281c2848761032a052203dcd331b76350c0e140799d2a184c0f2851b0c721bf40e6407593be2c84163878912462b4c09c85e913621a940b7830101a629fc46883bb0d1a14245298a510cce22b417184e280cf150423983c3038e07142d5859c807b13741f9808b1cb218ac58f8b2512462b4c74a8dbb1da600345908f2504a62ca469982c7034a136401e806704aa218403c80f501de03cc009808f07a22bb47228ea900e901e66dd800d1a66069426c83f315a6094c5948b25007a019c12a886103763ce42a08f2509ba022c72c862b0642248c74a8ed300f200341f9825316522c940338b21058e2c7c49180e280f3391408180ab0fca12447a68f4f110a1f1c2898105022620dc27d807902c202cc11a806e80f30e3c21687a90a36073421b8eb100563aa203ac7e503da221427d807880df26dc24782f10229019e01e800d1a66069426c8b2107e6094c59482c71e7215047928e590642137458f8b2512462b4c23987d500f60f0c04681c7038a056403780ed01de0f44275808f1c8a019c0a880951da63a541f9808b0c5607b427d863f15a636ec592800d04aa06ec43087c70202041406f807481db2c7c1298b2906421f542a084730786071c0e2806f001a2c8403d808d02b2053408e85090cce07a40ec813c812b03bc5948ea9012a2bb414f8681025e2522047c5e9136208a2037c55b0a9e05ec239800d16420fcc163854106422c94569869f031604fc12b83f9012a171c145859f01822cd424786b1088e0bc407681c108d500f60068d33034a136459083f304a62ca41638f390a823c9426e808b1cb218ac1908b1f164a248c569847906be02040478159007a01bc190833b038a071c23c85d504ae1bba037c00901de03cc03789b1100e0eea037c3d109d639140a88174801336ec0068d33034a136459283f3163e094c5948b210a8211e4047825510c206ec5f48009058e3ce426e808b0c560c844918ed300de03a434f819503160acc05586691e9a3d3c40f84610b92298c1c382a506e6123a037cb1f001a2c842a08253165211e404781591a66069426c8f3909ba0fcc045862b064236ec769814d0a1206d412a81bb143221847a7806f015505d61f98ad31d2a36ec7698b25001a09540dd88610f8e04040ba41518ab6153c12781be81573a5472281030fca124444287c7020a021e089883702ae049c26d84f480df241405540678a820c84172818306ca123a01ecb1f001a2c842a08253165211e4047832106be056469981a509b20fcc1638f391e4a13740458e590c562c944918ad31d2a36ec769803d06420cec0e281c7164a27b4397854101020d7c23c817b02321ebc09f825705920fe42e381510516167c15981e10d6100f603380e901e61a7c0ca818b01ae0f4412a81bb056639143e388610e620404082803d031a20dc04384fb0f5225d40ee4067801a2c842a08253165211e4047835f02b2069426c8f3909ba0fcc045862b164a248c5698e951da6019c07783d109d601bc41086970bfa09540968ea910c226c40f68e4509f61f94442807880df2c840ac80ef07a227b40d284d909fe2b4c74a8d4300de391412a8861090a1f9407b888502e9019e0068b210a82094c5948479011e0c841af815907e60cec0e382c7164a27b43978923029a04742848667033a05440d8837b0e6a1c9c172856b0ebe0f34247806703cd077628d8ea903b905d60c680df02e9079e1c4857883c300f4398418387660b9416e40df81ea03bc1e884dd1d2a1ba43d48ea9106e037c0c140459a6601120bdc4450a9617c4118408f8642023a07ccd8f02f603e20e4c3b50ce504c66dd8b1f0ac604c20e1ccc103f906ee6c781ba837f0914124824d018202ca0ddccc102f506ae26e8156833f3a54080810503333a5410d81c2815719643f986db0155065e44480bc82ab2cac3c48a7f058e17a459589df159e0b641a8855510421d8c34688c70f3902ee7a68f4f08ae0e3c28780850836055405d815316690556042843102a902ae32c80aa81bf26c406f4075906e146c75881e7086e01d20aac1550175062e569869f032a06620abcea9022e055c093851b00d6070c74a883882f7176c6a18b211a6613fc444882a801b06f40238003001905d628d812789f6026205bc7a9016e079203ccf3916520d141e88078801b06f42ae865f001a13f208cc9230e95038e59580cb1042062206acb2b05fa1bc4595892f05fa1bb420540cb9656248c20140a996562b4c491855280f31ba40e4407582fa02a202ec4730a4d01463508789108a067a01ace950375006e028801b00ba011c591802f163a2c7c03c8b250db2224419080750d4207e401a8757080e08d2040c4790ee5) (ReplayFast.packedGroup 6 0x35ec05e8064812f17ec19c8b22805b025c0164107822e044a024c08905de09440e8400d82060124247800d05120e0c328410182661edc0c640fd9a661212077cd8f0221016614680f6802f05040a28016802b0054077815c80a3014402c40fb964a1e7c59540f9964a046459540f78012140a079c00907b22caa078c0090ac9034621a8532810b34cc0424015802a05b2004c00900dd0146028806e802b06dc00a80d0815302a459540ef802a05a2076c015062503ae00a832281d303f459540e3802a096a06fc0150645035e00a83f281ab00541ea40d3802a06ca05dc0150b2502e61a98b2a813f2094595408d92462caa03ac9df165501b64f78b2a80cf208c595405f834e182c174825d034601d46bd405989ba396472283710f8e041441b8d7b024205cc43784db10e100ee01d83870d62123c0e58482804f0bc425d886a802f050c245401580de005c5908015008e2c8a00bcb25017e005459180270aee017c23985ab0f4a14b42d786f506422b3458f806700b203fc086808d0a82040c1448017070e02cc24789b705e212ec3ac809e80bb0434233402d83be350c6dc80bd0909009e013805f06420172013cb1f02fe1754239806f002a2c8c2bb805f0b561bbc59286f507660ed405f802704b2051c590815f00da068408684b304222a9c4128353006e076c4db8376802b2c7c00a801b07722c7200ac02d0172017c00a80110766203205cc0cb00be1dd405d8060805b00b405c80c5018e017c1d9880c81730a3402f80b8819703140e440bf80a201ba057c693015d02e605f80b8817702ec31e40bf864209b402f805c81770c84137805f00b902e60318283038a0fe2030cb23051a0182055c6ed163d024e309822480cb0414049405990460c3200fc55700c9007600b801d003e0162053c0a709fe2c82054ca8b03a5029e0538b1d00360ee458f40a7808e0a3431d81bd018e031427e81228137111c115409789fe2c8204ac17f0f4a0d9a049c4dd106d02463428509029a1e3c2b7408786e235ec6dd88611982021c084408f86521bcc031408d87e2043c0c4408b8fee15a203ac07500dd021e30d8400810b03ec5908d4309fe065a03dc737164901d60048047164501be58f801b07722c72035c17d035a064a033cb2311421e942f3405b907e137408b40459a860114590401380d6004a028cb2500122c8c0238b21163e2c8c43d87a511421bcc29240139d52067a006c549017100261f98b25001a2c8400486bf163d0026009811b0011004e02880091b76016c7928067001201440094067964a0fcc0068d431a66069459084ff08fe095443082c701163b4c58f8cc101f2123403385e905b2038a033c0770b1a1dd41298f39064215041778251030e13742208e45064e063c3be80670afa029c15683830bf205dc0a58e5902c2026c082815701b6090c05d4013964a2c7c06a83f3001a2c84163854108820c843be818f05de0c9c5928b1f139e0fcc576892f04a2061c03b858d00ce0ab427e87750bf205dc1d382bd029627b4042809b01521cbc05f876307ce041c0378013012d01be0f4827104c214a4385864c80cf16342f2405b80a2002402d8b1f164a0034590815500ee0c842be405b8012014458f805b064201dc0b887750a4d016e1f989df159e0c842208b25001a2c845bb8155074e01dc177854100b60e840c782ad0efa13f432f836906ca05dc0a5809b12461f042f0855480a32ca4129401382a613a2004c3f3164a248c569800900a21a9472280f101d20f4407980d70026017c26e8e951b76022c769800d04a62ca479c82a91d52396431581ed1a66069426c8255037621843e3819f00dd01460068d33034a1364004801316ee0fcc02f832109ba2c7c592892315a63a546dd808b1da6150412983ad16523ce43a18853058a038c1548d8f04aa06ec72281031d523964430862b0fca2214099805101ea03bc03383d10f8e1ba403740519cb2391459084ff1d2a36ec7698b250a1212440b387c7020a20dc75881e50a3618e40dc82b50c2221bc03d8cad012226d4366805080df04140eb400987e6004c02f8321163e2c944918ad3001a2c842a0825316520b1c071800901d2058407980871e9a3d3c2308513070e01bc059400987e62c94491801300be0034590825316520b1c58f80e31c8a032c79c8f2515a636ec045800901ea03bc1e883451a66069426c825510c216540338e5902e9019e6d28249049a20bc05989b7025900261f98b251246004c02f800d1642094c59482c7163e038c7228f390a823c9419084dd1b76022c76985091a66069426c8255037621842ca80091b760fcc009805f164a094c59480cb001a350c69981a509b20954430892316420b1c58f80e31c8a0c842a08103092206ec3e380a71d2a040404585951b1e208479c8f2509ba13fc76987a70d9a102c0338ea9195a04cc27d808d001a34cc0d284d904aa218403a408d826204940498eb1007a06641c7851b085a07aa004c00901d60d1472c80aa8013053422f88ab113e021c7a68f4f103e298c15285cf1cb200241668a1b144606d2043cdbb07e6004c02f8b2504a62ca40068d33034a136412a886112462c841638b1f01c6391419085410376022c2ca8f391e4a13747698e59015501d61f98b2512460034590825316520b1c0718e450116165479c85411e4a)))) (q (q (ReplayFast.packedGroup 6 0x1e7698096800b01bc0008b2300120a340058f25000a0064010852d03a2170400389030321001e0378e591b762c8c0048d7b198216240d182e910c200bc2ed80ef11160344003852d0b8203c400c8809065a39142a081051da6020401580ad04a63ce2003cb290bba0c14026400580de008c0008b2301e20cb4004828d004e001411e85cb0b660cfc0d0868100fa00940a58029028e13f417f8043000e10ac4a682f107ba204a003c0a500fe1dca002c00500de000459180f104690016037800116460a3401e806f000e0cb416d8001164603c4002803105d6052a002c06f00022c8c1538b21053607a419682db00a62c7c078804f000a01bc0008b23054e2c8414d81e9000e0cb416d805300e603c4013804f001e004406381c700d21be40a585f305f202f405a837d099e23e4223809b01561b341ad808b04bd001601f80330296015400282f9017a015c1be88f903360594223872f02c61e8c3ae838a807f0004591829b065a01cc01f832d00022c8c138826d069900fe024837d088e18741ad80e509fa1dca01ec063018e03140008b23065a016a014c06f018e01a2012c5cb0049001e037832d05b60004591807301e2009c003829b005200cc018804100d500a6037832d00022c8c0048d7b198216240d1800b01e2091c0118f251cb20dc41468dbb0296202417c87d3017a0df40cd84471da60ca41ad863b0052017c12e8d8f01de3ce443080d1111600f441f8045039d001e037832d05b600045918073163e03c4013828d011e018c06384cf05f2052c0198031007e01ac11b800680e717e415580a280d701bc000806b16460cb402480c500b501ae196800116460df422684470c3a133c1ad832901ca1f6a024c06f00023b4c1828f39164600246bd8cc10b12068c1e48dbb01a2002c0118e951e4a39641468049014201f4338810b07f60f7c7548ebd1b1e07b404384fb0dd2146c0378f250132115c060404980022c8c196805a804701bc0008b2301e20cb4004828d011214dc03b80f7082a0cfc11b82ad030e031c0348063057a052c15582f905da06bc1be831d0a0e026a00ec06f004600045918009051a1504024852d0b7216cc25c80c301ba123c00e8062809301bc2a080830d02009c11a86bb128d002e0378049065a0004591800b00fa01aa005c32d001501ae037828d0012150405e805b0ee6031c03484a10511019e0fb80ba80b715043ed400b80022c8c005404980de0cb40008b23010a002e037828d0012088c0058772808f146c5948f3900ba036c79280c8805b014c0394017830a01ba00ac06f088a0122005c06f051a002425b84b5042100060238d43017e35ec00583e91a66069459084ff08fe0f241b88d8f0686221c105804f000200b4246801701fa005458f405180de17cc024c5b90525005e27f8d7b1b7203f40904015802a05e43d2806f021a000420c8883011a1bcc19087a50966027c03380a9008e03cc27f8db900de3b4c05c8e591c8a02f4437805b107e150402480cf02263a5405b809300a2089c03581b900ea107479c80b10e3228dc00b84e681970054158406d802a01b203cc01500f100f600a803c8193005409340bb802a06e204cc015013102b600a81aa812f00540ab4095802a03e2048c01501f500ae00a802a810b0054074405d802a0aa201ac0150119008e2958015802a2c840118047164500761c18330802b00545928b1f122e00d437980850f4a2c9405f85ab0a5a005458f89cf003a0f9c4db805d016502165928b1f006a1bcc00a8917139e2c744da83e6806b2c8c06b401f9cb2007a00ec0351646007403781c71646004400785fb0df100760378035164617ec00e803501c5007604b88d1164a26c400a8917003a01f43ac83f5041d007601a8b23010a03141fa803516460c8400e826d0a4d021601a8b23012e0a3407688d1010a2c944d88015122e0a041b382c1012a07a410f8b1f08be02b4268811501220a7a056c1c5012e095c2d64085817e0cfa01ac01506722c7a013c1cb136202ca00ec5d516460074141401f9c8a02b200ec0cb038a071c00e4015802a2c8c06b401d84ae02ea00dcebd1d7e109c4264015964a006c7548097017e35ec76985ab042e11cc06b8db9163e330437988a10b12068c27f87a50832043443b88831a66175c1e4843510c2011c6a180851112123472c80271116363c090852d01a6013c301801d107e016c1238e95064204ac07a8107006a146c11381f3002a05f443a8f390aae007c2064027963e1e94592801b0de6043406b841910ee037c2fa85ef064215042398b25017e16ac04b852d0c0600740598235136e10f4110848f07ce078c01389d1139605ac1ba409781ae36e405f8d7b01aa350c1f48b2109e20f2443084ff019a3a5426e8cc101de040c0908179110a39647928ed3019a035c6dc8b25017e35ec06a8d4307d22c8c59087a501d613c41e48861086a03bc2468e95020213ec27f8cc1163e11cc2d586f31142040c09080c9009e03fc441887709ba04dc05b851b00d603d407380970269040e699888881eb3aa422f8b25017e35ec0778d8f164213fc769812100ca04dc7228eb10a0210dc4e884cd1512053a06ac0d7008e2c8a066c3a90b5611cc06a409181ea1e1404840bd8a82040a035cf2503de084c035801480cb3aa4032810510fa033426e812880cb) (q (ReplayFast.packedGroup 4 0x363c043810101de003c14d85571e722ca42ad854f163e157c19683710be6004447c8017026e01140e74015802a01140e78137003a23e400b401d89ba391459180091af633042c481a307923a5404383711b7601140e781291da601e200bced3053607a479c8b29164202dc28d82270176219c21b8eb11d520244065804700da1e4415f8383088e00b2008c06f00022c8c76985f30a8203c474a8009051a13bc05780b7067e146c340801d1e4a0324404838f01b60e7401d815b131e10f404e400f80de000459180091af633042c481a3000a15742ed83c91cb2350c0058e951b1e021c6dd80ef014e0a34031800f00de15040058001164600246bd8cc10b12068c6dd80050aba176c0688e95079239646c78087020203bc1468ed3163e023c07885571e72156c2a78371047208dc11e802701820f9c02889cf0ede3aa439286e90a36089c05d84371d6204dc02281ce801f0cfc06c8cd701c232b40c08121026e02dc06881011da6146c11385571e720dc405d80e71a661512005c001000a01bc591832d0016031406384fd00de2c8c007806f1646022402c400f82e20fe2005c06f0a9e2c8c2ad8089051a018c005805900de003c28b82ef045a00e413e400f80de2c8c146827f038e09f2005c06f05360a34004853708260cc42dd85f3002d) (ReplayFast.packedGroup 3 0x246bd8cc10b12068c2ed83c910c2165474a801f020239646a180350b9e26d46568ed3014e01747548d8f01de13bc0098eb10a36089c0338065086e006c0c0400f800a0ca42b3400b806a01bc0008b2300120224146833f01ee01dc002818700162c7c155807b0b9e26c4038400b80de0004591828d011203dc03180c7018a0fe427e82e70981001601a8004800f391426e8105000d00162a080011646002c0048d7b198216240d18dbb000a15742ed80d11d2a0f2472c8d8f010e0404077800f0aae3ce42ad854f163e157c1968371002a0004591800b001235ec6608589034636ec002855d0bb6034474a83c91cb2))) (q (ReplayFast.packedGroup 2 0x6440480ef000d002e037800116460a340058035001e018c155829b163e001404a8e45035236ec0048d7b198216240d185db079221842ca85cf136e3a5400f83210202013c07882530a8200dc059800d1e720cfc29682e5093e01f4025806101de0042009c06f0016000458f8005012a39140d48dbb1646) (q (ReplayFast.packedGroup 1 0x140008b1f0b9e025472281a9136e2c8c0048d7b198216240d18dbb0bb60f2443085950016273c72c87e5000e004c02740079e4a03c412980b31e72) (ReplayFast.packedGroup 0 0x2c94002806f00022c8c146863b037a000c06383210aba016a002c06f006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400002040000040200000000000000008200480a00000a4100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400002040000040200000000000000008200480a00000a4100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400002040000040200000000000000008200480a00000a4100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 50, 53, 55, 77, 79, 87, 90, 101, 107, 173, 182, 206, 213, 234, 250] 0x4000400002040000040200000000000000008200480a00000a4100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
