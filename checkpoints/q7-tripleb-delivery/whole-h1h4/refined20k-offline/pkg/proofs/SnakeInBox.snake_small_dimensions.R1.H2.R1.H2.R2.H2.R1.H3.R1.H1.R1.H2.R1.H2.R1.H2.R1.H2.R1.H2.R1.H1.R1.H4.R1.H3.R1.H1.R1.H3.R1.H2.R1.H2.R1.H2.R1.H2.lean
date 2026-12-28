import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c658c7)) (.fork (leaf 0xee1d439863) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a453889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a899) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x13224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e635469893)) (.fork (leaf 0x108175) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea394718c5)) (.fork (leaf 0x17627c4d893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224447889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2cc52895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x14e29451883) (leaf 0x13b846))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xbf57723a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e634c59873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b22644a889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec5989b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2d459833) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14227c4e891) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb6565234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744a81d) (leaf 0x13583a))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45a8ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a62cc49883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b452825) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xc6d8623e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fe37c6789f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x105603262))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19623445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce38c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb255d2b8)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc4782f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f636c698cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x18620c21803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc357f23c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2944682d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5583b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5b036)) (.fork (leaf 0x1762dc59893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e899) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xba56d236)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x112a23)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744c895) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xca58d240)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722c454889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c63897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc54831) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a224446889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1c629c51883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc157b2f4)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2c45688d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ce39471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7)) (.fork (leaf 0x1762d459833) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f899) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb8569236)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2744a88d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xc8589310)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0x123896))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722644b889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xea1942a845)) (.fork (leaf 0x10e1b9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0x12a824))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb4561234)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xc4d82302)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 27 1 0 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1762744d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x73066)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844e891) (leaf 0x125643484))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xbd5732e4)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1422741081d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2bc53827) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10616f) (leaf 0x121812)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc31833) (leaf 0xcf597242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1722a452889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d88b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x15629c51883) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc05792f0)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd219c32863)) (.fork (leaf 0x17e2ec5983b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2744680d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x5)) (.fork (leaf 0x1762d459893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1c22844f89d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11b806)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235462855)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744681d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1722dc5a8b3)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc59897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xc758730c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 6 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x15e2b45588b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023846e8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10915f) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45a839) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c456891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x138840))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba354698c5)) (.fork (leaf 0x106a0b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1422744d81d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f636c6989b)) (.fork (leaf 0x13625449883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xc3d802fe)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1762744d893) (leaf 0x133836))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744c821) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbc5712e0)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x12622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x115623444))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xcb58f240)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 7 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x131832))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622bc48831) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e25c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb155b2b4)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3a472865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239454869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11e88c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10e1d1)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2c45682d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4888f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x4f01e)) (.fork (leaf 0x1e62d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f891) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x104169) (leaf 0xb956b236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744a893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x120890)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1422644a889) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023fc78881)) (.fork (leaf 0x16e2d459893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xb5563234)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43a839) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16625c49883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11f88e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x1722d4598a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1822844e821) (leaf 0x126645274))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11d80a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4d897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1622a453889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10a16f) (leaf 0xcd593242)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xced96242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c698c7)) (.fork (leaf 0x15224444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c53867)) (.fork (leaf 0x17e2844f81f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f63746d89b)) (.fork (leaf 0x1a224447889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c629451883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xbfd782ee)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2b45588d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1722844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce19431843) (leaf 0x20238440861)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023f460881)) (.fork (leaf 0x1762d4598a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1822844f89d) (leaf 0x139842))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb6d66234)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x17e2ec578ab)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc4b837) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xc758723e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x2023846f8a1)) (.fork (leaf 0x10d197) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x20230440841)) (.fork (leaf 0x1722d44c839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622b454831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2c45782f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239462865)) (.fork (leaf 0x1422744d895) (leaf 0x110619430))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xc357f2fc)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x15e27c4788b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5d03a)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e899) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbbd702de)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xcad8e240)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45a839) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0x104151) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e22c457891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c71867)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x134838))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x16228448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d452895) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239464869)) (.fork (leaf 0x1c62cc51883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11e80c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd619431823) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2444788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x87)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f899) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xb8d6a236)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b23544a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x17e2ec5b8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16a2744a893) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x120810)) (leaf 0x3943a86d0cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762b45588b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644b889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xde19c27847)) (.fork (leaf 0x17e2f45d83b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc7e881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb4d62234)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea35469895)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11f80e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7506a)) (.fork (leaf 0x1e62ec59893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227448821) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xbdd742e6)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x15229c52889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x108a0f) (leaf 0x121892)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61d439863) (leaf 0x122814))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d22a452889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c69897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x17e27c4d897) (leaf 0x13783e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16629c51883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xc0d7a2f2)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b45288d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b859)) (.fork (leaf 0x13e2444788b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x85)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e821) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb7d68236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a83d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x17a2ec5a8b3)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xc7d8830e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0x10aa13) (leaf 0xda19426845)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622b448831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11a804)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a26c4a88d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625449883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10e1ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc4581300)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c828))) (.fork (.fork (leaf 0xea15422815) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a473869)) (.fork (leaf 0x1822844e891) (leaf 0x125643274))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbcd722e2)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2bc53827) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10416f) (leaf 0xcbd9031e)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 7 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d454839) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ce38c63867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb1d5c2b6)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c69853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xc2d7e23c)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4e89b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5589b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4888f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5a034)) (.fork (leaf 0x1762dc598a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f891) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xb9d6c236)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e841) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3946a8c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xc9d8c240)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 7 3 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x202384688a1)) (.fork (leaf 0x1722644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc70881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xb5d64234)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e434859) (leaf 0x12781e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda1341680d)) (.fork (leaf 0x17e2e45b837) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xc658523e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e821) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d88a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc56891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a453889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xcdd94242)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8633b8b5b0ce103b607580ed045d0e7e3d889ad12c10e36418883504510e2e55881ad160206a21bcc08114c62ac21bac1230dda020422981a286db2ad443881bf10e90dae17b836985220a341134367852e0a54113436584ee09f411743619ea23d8215cc2b91b5d0d7615c8dac86b70ae46d54359857236a21abc2b91b4d09161228cc286ab09146604353848a32fa1a8c24519790d3e1228cba8497092c65a434d849632ca1a5c24b19610d161258cae8687092c656425b84b6325a19ec25b19290cc612d8c92865f096c648432584b6323a191c00b190d0c761538c3086370a9c6174319854e30b218bc2a718550c561328c0e85070a0c5ff431385062ff2142c28517e10abe1428bee84b32f84157825917a50c0e1578bce80832a9402042fb947613dc36c42f99572297c3e5899a85ef0bac16c42df8cee2cf433a42d58a922a143a642d38bd619d2168c67b0bb218f2167c5ad0b5e2b22030c061044d0b3611a84ef107a138a070c0e115590ae66d180011b490ad664c85e119350ab603a806e807f093401f8254854318f459b863a84eb301c604826989f22aba12dcc8b046e3232125cca91956048e2fb85f91562048c55c424999322bf464d4247998a185c6634245996e08ec65c40b58a7e02d455940d398ee31d457c8c4a819f317c0678c608017002c6388c5f18c2037c00582a5054e31c40698c211862310c00582a704ca31c40698c7318ae31646258c3f185e0ad460f40df986a2bdc61b40d398c2317c60b8ae91831002e15c80d3054e30cc1528c25054230541418c0501be091c124824b04b609140058f5f1eba2e52005c00b174509161228bb084b709a45dd424b84b62f22124c24b17b1091e1238be881bf09d45fb40d3854e0a941328283050a311c6248c35186e30c46108c23182e30646088bff17e2034c12c824917a22f4c5e68bc101be2efa069cbe117b62f7406982ac85730a9c152826518b6317462582b1188630c461182b5981e301c5728c088563312c61a8af1186d0abe1578bbd04662efa157c24917810ab62c28aac854f309c11c8c28854b09941508c1284cb0a94153826504b209245f18be517ba2f445e98bcd1782036c5df42a7850a2fca152c28318010a86150828504ea2fd2150c28318050a165f5800317d90a0e5fc823517f509d6123826517cd091e125824717ad092e12d824b178d096e134825b177109a613482751eba3d6c5c9427580162e82134c245175d0996123825917a9091e12582471789092e12d824b176d096e12d82651eb63d645c8426580162e7a12dc2451759096612382491785091e12582471769092e12582591eb23d5c5c7425980162e72125c245175509261238bb30492092c7aa8f531715092e0058b98849309145d34247848e09247ab8f55171909260058b9a848f2ea4122caa91749002e5528b968013002459a800a84870024599800a84830024598800a847f0024597800a847b0024591800a800f0024589800a800b001456c80068477001456b80068473001456a8006800700145698006800300045688002846f00045678002846b0004566800284670004565800284632aac5538ac4845f2aa45528ac284532a9c5558ac0844f2a945548abe844b2a5c0054223951a002a110ca8b0015087e544800a843329d4005421393ee002a106c9f30015082e4f8800a841327bc0054207923e002a102c91d0015080648d800a83ff246400541ed922e002a0f5c9130015079e3f18006838f1f8400341c38fbe001a0e0c7dd000d06fe3ed8006837b1f6400341b58fae001a0d8c7d5000d06be3e98006834b1f44003419f8f46000a0cdc7a1000506663cf8002832f1e7400141958f36000a0bec799000505d63c9800a82e71e44005416f8f1e002a0b6c60d000d05a6305800682cb182400341638c0e001a0b0c605000d057e300800682bb17fc003415b8bfa001a0acc5fb000d053e2e28002827b170400141358a4e001a099c525000d04c62918006825f1484003412d8a3e001a095c51d000d04a628d8006824f146400341258a2e001a08bc515000d045626f800282271364001411189aa000a087c4cf000d043626680068217132c00341098992001a082c4c7000d040e26280068203130c00340ff8982001a07ec4bf000d03ee25e800681f3126400140f5892e000a079c49500050396249800281c7124400140df891e000a06dc48d00050356003848b0009034600384890009032e00384870009031e00384850009031600384830009030e003848100090306001847f000102fe001847d000102f6001847b0001024e00184790001024600184770001023e00184750001023622f80088117116c004408988b20022043c4570011021618d800880ef0c640044071847a0012036c237000901ae11a800480d30834000406784120002032c1350009018e082800080c3040c000405f81fe000202ec0930009016e047800480b30224002405780da000202ac06b000101360338000808b0194000403f80c20012015c05f000900a60158000804f009c0004025804a0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ade6ac8d5b1a96353469f8b111a6d1a5e3778ab08afb0b5c57782e08aa71d543a143e793ca0f9c55c449b82420e1a237c25515b60942201c3ab08510e0e55d833706470f941d9431b8166076218ac89d11322b22186c2e5060a0b820fccab10a16100a0fac77f156607d40fc8ab10f0e2ab2158c191031e089a153c30b061a2ab4152c50b0b2109962fa866c84b70b1c4508ab484970e0c55c42498466126a122caaf0dae2d5c36940cf8bae1b3a066c46f1561002e1248697048a092c1418ca704b60c6c18a800b04ca0a941538c8718ea322461a82b1019a30dc63b8553181103366078c23019e30dc61a8c7718ea305c60c80cd0afa2ab2067cc31183e30bc6228c57019e31b218ac315187e0c8c0698c5286370c8c069831b18ae31bc0058c888d2f091c668424999c6338434b824919a51a5e1418ca3069a0d5419ec247199d0a0e19e8697063231bc141831b18b11a5e642831918d2317c6308c8318ee2bec63a43198506315462982b1050b096461d428384b20c54620425986321a5c35b8283050a1a5412c46b784ea303234bc63118391a565ed84bb17b91a2e6ca80071b2d1a266e780051ba10c463448aad1d2e0c4474c46899d2e243c74c46879dee274c77c46859e4616fc790466b9e82090c7a1431d9e9200247a5431b862a311418e8631054a308218ac31b0cd609d418a466b8c62307a334cdc10f9a370a32cc1a3156119465578a390c8f177c3674631982e020c60c462f846208e41174629894618fa311c5eb0ce518360da81a512b9182e40b8811036a12bc118460190361802304caaf0bbe2abc51c87690da9181e27886d88c0b1b5455746038bbe1b5228fc2f505d6147c2ba4601904208c22ffc1c7037a25822fec52d0942126a2fdc12301061bac0d145f9955a16f4295c52b0a5a08a21cacedd072a3b7a2fbc67102b6043c11845cb92c62dbc4b245c990de2ad22e3c6cd155d056e336815b0ce117161438281045d06b60d68ab08b872aec1f183bc8b832ab42a4877b0b2116fe5278aae8b7b2ab42ca81250b73168411845b781660c2c16d45b3946e248c51645b187860f3c56345af8f9622520e7cab3030605540f881ce823f047c0d14391813a2ab21c7c38f072208ba2d6c0a1014a089a2c7c341067e089a1e8c3c507a22b1a2c6cab510ea2dbc43b4125955a165409285908b170d94127458990e22ad22c3c433064e10a22c2c8950846222a2c1c5b70b722b222c0c9af135626a44d682310b6216cc564457f9dba26c476f4569916a22e4118455f876a2aea2aecab10836104c0d1455b9a9606ec6a6440b90a6102a235cab9156211ac2fa8a6107b2266a2acc499134915564dd89b51591148e559875b0a4514fe33a8b390ce5149e55987790d661d1a292c8b1115608c2291cab30c2614bc3bd84628a43297c09488948a3f13cc55a449d920a127228eccfd1a25146e59d859a8a33297c42587c90a2f22545a3888e8a2b2acc309874a8a272aec199851187c6135a287c879156914364f384d889f32aec19984e987ca135a270c8951692224a26fc7c5032a224a235cab10f06141435b846a83a3074455944dd933e2dcc4d144db8baa173224ec7890939136655d83b3164e0eda246cabb07c6123226bc3b31575135608b812b0b2d08fe785823f1e19134e5408a98899f2c340e844238252108a266cab303de1152241c7cb14be120a073c0e71559132e5138b6d1459132616d8b1f05ad020e041850d1559131e71a8e4a898b3a8c11e8ea489873cb4261447388e63cda261c4731e6911fe23f8ab4898326ac4d48ac8897f14c42b944bd8c2210062f88400893b29fc54c449994b6294c56444978c8a195c31f44958f061dec3c584551561124e4d08ab8891f165c59c859883272ac40c9848f155d124653085ed1335123e37f86f8891b0c7c1d9448b9502296c3c08a9889132ae44ce8b89134111de52f847688d711ac55844878a56138a242c5db0461120e224888a89031a8c2e6447f857e2c64160447d8cfa1a0456443939dba0e4c76f447b93d60eca23cc817167a205223bc7cb111511d64568ac888e73cc41208f3288e317d44cd446f8f0611aa22fc45f1559117655684b908b911ae53085f50ddd1126426844888cf1a0433d842b081208c2231c74516da1d2a230cab1108a100c53184090dea0574118445f8b222d2c2c9445d955a1dec297859088b714dc2b84459822a08a222bc8fb112511565598187082911264258228888304c40b08230887f19b45af866e887b15c45a5856e886f1d945574435826608c2217c63716be18d2215ca5514ba2b22213c7c5101910964498b811119108e0f382308843352c0d98d4c883f074c55943a987522ad220ecab907b20be220ac1cf1565103e42986b70a6e138a206c19b0451102e42882288107020c2878ab0865b0cb417c4409911606c444844039562298c3774401846e1aac2e985cc87ff1aac1feca3b14490fee3478695074d0fe63e4888a87ef224c5ba889087eb297c419888a874718441d143f38ec21d9c56443ef90222dcc40a43e994562e0c51343d9926224cc11443d79566063c0aa81ce879b0a4c4458a5e8783113c5378ab0874f226c1d343b991ce238c56443ad85e60b641d5c2990536089a1d4c36d10ea0e9e44f8230874b2ac4226808103450e8e2f889330b99) (ReplayFast.packedGroup 6 0x1ea470c434586261ae470143138cd20c4c1a283571b7119a63348dee86271a1418987a71afd1a1633587a51ad119ae31787a31aa518be2a987a11a79154e2a9879f1a4d119e33e867f08cd154e1a7879d1a290d3e1a1834f19fd0d0e123834319d50ab611a801306ce0ab2123c325048e3362050c14d1566054c2a9402d84660144016406f846a028403a818500dd0a06143881f10520a0431744818c3a249c11b85f10bae1202243c84d09d608d43568507090d119653887b685171194145425984b21f72157c25918ca0abc3438c7c864b0964192866b18cd08fe11f86848d2b1a5434247d9847e1f62424c6950fb1210676c8eea907f3b6c774483d9db23ba2416ceb91d9520ae75c8ec8903b3a1c1ae481b9cbe39da401ce611ce91ffe72f8e748ffb38d472647fb9c1a388a3fbce0f1c451fce7078e248fe30d4c6fc42b99ae60ae23f7cd7505711f966a48d5c8fc735246af47e19a3634c2005c00b1a151f7e0058d088fbb319419242598fba096461e47dd9872314218ecf3b06390d5679c831c869b3cec79f433d9e723cfa04fc09f19e50c0e04f8cf08017027c0058cf485070c0c66d409f8fba0cf41aa834d013e0a0c65247dd8606337a3edc30319b90c7679e831c88e73cbc23946859e3e1a123eccf1d0d091b3678d86cc8faf3c64366423f9dea08fa34acef3047d18c67788694898b3bbc318435d9d2a0d721adce9306b50c4674884c506223a72262c4c51d511f5673387d39ca21f4671e87cf9c561ef670a87a99bfe1ae63348dea86a736fc1a943519b7a0d421a5cdbb06951a266db83448cd30d5c35c86891b6a19a46e246898d12374a35ccddd1bbd0ae66c282b8865f360c19743179b020c5a345cd7d06250d5e3d383570d1635ec35c8d8a8d171a2c6cc47a79aca1e966a787a39a721e86691879f9a221e7667d834f99ce0d0e1238cd4864b31ec15742478d0e091c1a78343193a31e41924247848e3322343cc630cd730e46264275979a09d21b0cbcb04e90c761b0831d0cd63d1a18ec31d1e9d0d861b086870cd63d12343c31d1e9908fe11f8f090d0e3bfa11fc23f1e251a5634a8f070d0e3bf234ac23f1e2118c63188f050d0e3bea318c23f1e1d0d761ae83111d410d762628eac86b70d6c1888e9e86b71314755435986b20c4474d4359898a3a9a1a9c35306b219a46e643598d12376a1a9cddd1bcd0d461a883530cd2372a1a9c6891bb10d466ee8de486970d2c1a886691b910d463448dd6869737746f14345868a0d2c3348dc686971a246ea43459bba378215cc2b9068a1ae46c943458d163682197c35d065e1ae46c8432f8d16367a18bc35b062e1ae46c743178d163672189c35906261ae46c643138d16366a181c30306a6027c650834a8607091c66642af855e0d441a2832f193d0abe1238cca84eb0c5c318827506260abc18186948bc7178c557433986722ae4494479b9e020f9c7814595925a175c35585cc889f3a3417a8e8a82eb2ab43ba859502ea19ba1dbc44d089e16bc55c406195762a1455983b7077a055c0304107846e052408e81068f3300043f387c70f4d188e33d86228a3f0bcc28f46298cfe18a22fec235012e0204037458394c62ac452f8a65023e2ae22c0c2330bf9136e11b84da89a726a44d585830b01002600484d2893b002424e4797846a121a196c31f0659103e11a840e891700242454193830e064a0d1cab106ee0df40d14795947224ac51243a3846e0e8a1d9c3b315751b5e2b98b410af11b5655786d716861b5226ac4d5155912f649984bc88c7118c5594095847202521bfc37f15711bde37b8ab08de71bcc55846d38da62aba368c6d1155d1e4e36b8aae8deb1bd455846f18de22ac2003c0070f290aee15d8ab48f2300043d3478f933a2ae23c6c9a515711e2e4cf8ab88f0f00143f2477f93362ae2234c9a31571090e12184688e8f1d1c55947438e862aca294c2390a511dce43b8ab48ec721cc55a420f8002083a3acc8751569134600184d08e9f08f4490474b846e041a15ec2bd15690afe15f8ab485870b0c55a42c185822ad2307c23b0c1d1d2611a806e8e8b08cc016473387022ae21c4c38915710e1e1c38ab8870b0e1455c43bb87762aea1dac3b515751cae1db8aba8b9b08dc2e641a7834e2ac20d4c1a91561080e0038202835706ac5584723877a2aea390c24315211c660048a988d971d24559459b8d9e2aba06ec0dd155907560ea8ab283af075c55941d383a62aca2cbc5971559138e11a84e28b33166c55645918b222ab22c9c599155911b62c98aac86631d2c55943198b2a2ab2142c7411565037e004846c813f0cc404f8c7f01a631d463b8c810b4e2ab46308c65189e0a1461a80b5186d027e365831918c2317c06f831918be1b2c04f828518a230e418b863104ea0c4c157869506062f2c56e8bcc81bf312c62780df0509027e61a809f186d1c5e0f881d88e2b398c2928e648e1b2acc3a18b630e8d1c2e05880ad044d1be63ab84f70ae91bbe3e583f48ddb33dc3418cf88dd70cac11342d38cf60b4a374c3a102b619fc11846e7916622dc56446df87762aea34ac69517bd0c6618c8c688d0b1a1479346cd8d0a3c92365c31918d509d613a8c0a8c6318c460d46c99c2209fc70946c59a961c146a646bf9cc6228473246bd82fa162235dc005045d1ae66c481f51b0d))) (q (q (ReplayFast.packedGroup 6 0x30da3a0c87d12461372293cab30d662acc293877916c21d02583c92310fa2592581c2310f76161257fc85d15aa08a257ecab3029a07bc0eb4afb9dca3b9c2bf8ecf1da52be63d8823095ef12843b2863695e33b744e68ede95df2acc0f8809b03a92bae13a82b506861bb428e4ae987a6050c572c3b516561caa570c24f15bb09e413d8ac68de31fa447d88e0894f129c24f82488d2f1bc45b2869695b72ae426e87cb0982277c3bf46a18d422aba56cc9b1073a2ae256bc755155d2b5651b8ad38f5a257a3efc90b11f61322005c2b50fbe2b54672817b15a6002a56ac303001505ee0bd8cd28f372aec75783391d610ad615a8aae86c31e6c55d427584ea12941b04ad38506027a4f8cab3013607dc4f84ad182860f8c1df4acf87c60dfa50ec1e5149e166a506ca1d141a1dfa566c0a91339224e0df81a5112527364e689cb04612b2e2a384b304912b16027890315592b0e17782e29583150c2a38228957f16144ae496f92de2ac255ec1bf034a225255bc1c3035e2252018c0310e892aae07f810b08d925c62cb80fd0b2106d60da897095532cfc2b94aa58b46169456447b3956a1ecc551c4f70b112a865a0850e95372a6c59f88ac953f2ab411884af0b79012601780490e892a761f283be8f2f14143cb48ad955e1bfc4564a9b955e1bfc2ee860491e71f2c4d341618b360584369420f8456083a17fc2ff11e62ad254cc0350e892a5e08681090add2a56556850b08bd2a4e33d85eb0cdd2a460ae866e8b5316ac2d48ac8951f2acc0ef8143083d2a3633d85e905bd2a2e4918a2695130f9c4084a87889a10a253bc08100dd29d63688a7304b126de55981ef136d29ce093813108d929c633d8230934b222c4d28895025208c2532c67d0ce12966041865894a7298c528c50b11151b46095811708d90abe557870109ea096655786d116a61b4a069c25901a60aba109c2131591293e2ef8aae949737c4702469399ee1a4c67c4a458bb21d9417d4a419dba273476f417b99ee05ec67c4a3f874e145c1fb87c30a0208c251ec507045128ce3b0831494172ae41258b1b070d275655781e513aa17640b2863c940b227c28088908e073b04769426584ca17d4381468d99ee1a3467c4a019a4234a22b4ce630ad239924fcc6f502ba1a5a4fbc50f025e16224fac183030a089a04ac07f012927ce4088b71102527c655981df026e107a4f7caaf0dfe27524f6ce3b1c85279e52f84531571276e44a81291115275e0f181dd158d173e2e785cc83f3298c28581f902ba1bd2381c0ff0ce91bf637e8702844712e4556416f82de088c56449d5955e07942ec8604938f173411449c182c618124dfc231074e1efc44b47038e062b224dece5b1ce126ee6d8821d1b6526e655981f7136f053420a49b587c61c8a116c22d041d26ce08180fb08d926963df88950386205a4cfc99f074e22424d1c1f108a926863df8816933f2d24281896c933b0bbc16c41058c6e041431e499b9d8a3b54772499584b608ba4c8c5df0c69064e0c38ab112ae2d240c9498f8e0208c24c6c1f11559262e3088615045126266948d3e90e321c455d498789de138a4becabb07ca24ba4b8c1e7112510d6556850b1122102421a859692df1c0428186f492d72ab4484896a92db0e9c11887bf112925ae556850b097216424adcab3082a2c0c0ea4957956217a437f86f692ab16645a38318928b2aec0a183cb95760f2c2af4943955a167c28085968327061c0c98ab0925324a455d49418a0e138a49ec3dd077d24ee27b87650ae124be55d814d09ad24a60a683ed09ad248655981dd03d207520c9c5e90325247e55885f50a1629ac34b491d8eb6234248dc231038e06f44ae4919821a04242b9412d8b3604b43024917904e208c56449158b3e13c42ba49138bbe274c4b2490f8eaa1452053c0a3014e089a482c7550c361d32480c3e70e5508763d9821d156923de1f383ed10191ebe3d7879891eb0f4c01d824c8353069c57f81a891d7061c43348d58eaa2346309874c91970f9c39548c987ce0f8c4064747850a2d843a3461f8c3e187411446218c420ed2463c13f044d230e269887d09461b5a3dcc7ab0f721e4245fc9dd0d0219c245ec7710f02130245dc1250632043443e44dd89ba2ae2315c80d102206bc2fb461b8c36186411446278c4e18ac4af4007826604d400348b993a600fa26dc61909b522de279859f0ae922d62ee8230916725940e0895e915b177436848a9924a249c11448a1829a1d5430b8330910f0f244384873924a21ca433c0a910cd21f64d689af046121e619c833310ef28e45124875814e218a439c7ad0f3121c61da8b070e451bae19486ea90df0844107486b831a062c1134215842a083a434c4330851219e0f781df026e0762431c03302a21d12430c54109c52176495892d0451216e34f8aae90b324ac42bc7c50f21067e0cc819f0efd21561e48abb063e170a3eecebf1da10d667598e8f06b11f567348e7a8fa738fc72c47d19c7e394a3e7ce171c591ef61898e008f6f37b4700468b9bda381a344c68b0d111ea66a88d668f4f35446b647a58aa634ea3d1cd251a751e866928d40869f0d3c6894247848e33ba3cfccd719dd1e761238ce88d73335c67446878d0a1f5473e46858cd21f4c73546698cd21f4472a46698cd21f3c720466986ae1ef47174357868a) (ReplayFast.packedGroup 6 0x290c4b0444f889e20b21aec35d10590d2e1ae882a862f0c5c1a543038606341259fc09f1a0d20b659f882c8d0f2cfc7634359862239a4740435386b226ec13a82b50d0d0d461a889bb06a637ea5f2c3511bed2d061a88df486230c445a0435b9d0a0d6a5efc0b717c929be1f38aba8a6702d42998aac88a729bc2298ab08a9b02d42a68aac8ed31da4557454b816a152c556491b955e177c4e9812d0c7a1814087816512352d860628bde812b007c04a47418e822ae24eac1df13a9064e0c481928d4320bc27786a0966b0f4c5b0469595661dec34a41e583be0794527863c965f031459749eb957627ac4f18b350e452ba65748aba9767077c0f28a4f0c6d2a6e54d8aae83f307e455849138a5e1dc42d183188f5f24943d7490f8792244a443c90f15652166425885890c31a9427788608937221c55d43bd87ce0ef219dcab9089a126a156c00d05590a5619d82948b0312cc2c04ba7908e1a82550c81f0b8a20a455047479dba3b7c1ca8ba687032ecc55940718e8e2aca035cab900d601c41c04c0d8d46174c30c85cc90e720e4439485590aa2aea553c1890c2e1cc420a47b5843a2a9c3da479f8fb61e7a207c4ed0a12103a5edcbdb15611a5e34b8ab0981707c45584c0994be28b2603c90b121223ec55680b305b9301651d8a289807298c5144c01866a0cdc1134bff8d4e28925fec0ab0e912fee2e9859a951720cc52f8a8a97f32abc27b87650ca12fde52f83e897eb2aec5f9c3c907692fc62518230841f0cd41074bef9d060d6a336c4b90cd92fb60a58beb80a61d125f4c1f508292f9e4198a6311212f9605c822697c712941264be186120b825efc87d0bba25822ebc5d70b992b7656e825497bb19fc3394bdb83e20e2a33bc10b01fa19da2f2c1f512b5173e2f285ce97b3061c5434b65955e2d942cd4bd7955e1da42ef8b6514392f5618582e297a702dc3a44bd1815602bc1134bcf889e20aa5e6cde91be12f2e2bf8ab885970b2c35f8ab4979339b45e3cb411cfe0c424e2c9c51dbd06a60d48ab0978b15d459b857694e319fc5384bc387ca2ae20b4c16904610b2e73182cb1cc903de63b8c7501ee2c3c5564afb95f618c2523ca470e412c767088b1d1c251f563ea8358978312e440849a191f626822c8caad120616425a6c90311d2238237acab3050a2d3436546f38dea2d643794bbf8a6e13ac34e8bba96cb2d942e34aa3956234d436289f99a7e35524cdc631167e266a2adca3b154510865518ab481db156c2108ac6812b03b404a406d86fe01b41c346758cf617a433a4435956225c44fc8434977b210c42382289777211c28484e2852b0a54108820e977328e45834bb782ae00340198baa976b00cc12646b79ab61adc69a8d3e9767075c5768414976321f4234448f891e2ab25d7ca5f0b652eb605787449757089c2d68744975312dc30a84a104912e9e1cc8ac68b0318542c04ba59a962cb46a64b1584a22c541274097812e02641134ba3967e3b125d0cb15057d2e7e279823093630e6c4d88ab8973b15442a7822897372adc23c4b998106222a5cbcab30aa22d6a2f1c5e312b92e5647d888a97270f9c1f18ab914be1e325c6c4ed0f5a08a2571cab505862b8c15e4b5b8126023c5c68ab28f172ae43c68b5b0f152e4651b892316a92e3e4e68003045d2e363aa861b0e852e2e3538a3b145d2d564b08b5512cd2e0e3598a61145d2dfe3538aae96fb00dc2c54b7b9476166a5b9c15d0ce52b9e3e48790834f2ac40d58ae7034d2dbe55986a70eaa1c325b5c9e305f116be47d85ae8def07d437b44599246297c51740f581ea066c22c4a8f9bfa38746f487b692830bbc14982d8886f10dc32846a18a8625020c4c6a103122ac2532cab301522a3a0c0c77514c905fe67b8cf902fe060411745b98b3e16e25b3c21b079209325b1c21704a903c625c831881df03bc0788ac696c3177c4e9863696a71dec46a4b4b93a61caa5a4c36913392a8611d82308f672ad451d87b2903b2ad455087628f372acc29e8a850e191a56297833086c30d8434a444f889e20721acc79b089e0d62262c36109890c4622783108fb70ad43ed468993761a22189c2b5137609d41898e06869726ec1a5466b856a09d43358d6c86a326ec1a847f193761fc2181c2b506050a0e15a8282848f09d415a8246813f0ad404f4345856a26ec13a83448f7b09d415a89bb0f791e9615a82750f4918be15a82750c5d19a613a89bb056a19a21abc275056a26ec1ab8e2c8f3b09d415a879c968709d415a866b1acd0d3e15a8275069d0d0e15a827506850c9615a82750649034e15a827501a5154e15a82750aa635023f0c00b0fc121261b08848847f0d8411f47d986c21f62318c3610c6120b63cd882c90571e6c415435b889e0d6a1aec44f1d120d725a0c79b1d692cfe3cd8eb6967b14d429c822883fb11441f0830f03fa037a0a3c1470296089a59dc12103552cd618f8ab8966705540ab822696631adc68f8d28965f2ab406384ad0b792c8e31484a30cfe2c8a596c7130e1e08c2594caaf0d321c0412249e593ca135a545ca3715152c9631f8b2396aa18e2590ce110502384a58fcabb07da054426b4aa391d22a8a58dc4b913c6203258cc27d006e094a58bc6b314c6288a589c503111d1c4655784f50e22171a23fcab505de11fa587cc770b4e31d2586cc350a66)) (q (ReplayFast.packedGroup 6 0x2d4671862e8cd3339c67180b5167e19a23cec0b50f392d0e05a8ce316850d3e05a8ce3069d0d0e05a834281a702d4069451d99c614722a9cce3016a154a3f0cce30fc1002e671800b1a3634ca239cce908e5130e67484c29a2b339c7184d1399c63462688cce31a2d34166738e328df31d5c37c8d050dad343e55687790b72146e28d8596952f2a5c4074773952e0e9c11881bd0ee534363e5878c808f011c3a24d0b8a5e16e42bd416182c20ea257ac2d915ea0b82684c30b01660b5a683cab90bd626bc2344add85e22b724c7c6ff131d00b601a802c9a0b129467fc2ff049933f601a8c9482c72ae447a85c702c605642344cfb8e160b5a54fcaad0a5e24244a18a9e91eb05740b6849286af0bcc47a434599c6339c05a83450f9e33ac1ab49cd936208e44e64cf5843a11ba101c683040518ae25c81250c551e9e3d3831697ff28e45ff4cf3955a240c0784cf180ca08ba282c50519b133be41d8c0499d72c746fe4ce999d22ae47948a6d1e5533a679484531e55339e7138ce71c4e20dc7144ce7956a0a4c71446b79a8a1ada4e0c61f0ef61d32382c16d13811b1e38281b91561110636386f90ae2040c2204759956a20bc474875899c734340c48d0e99c32aec1e9887096632ac469b8d431661337e05482f305b1337612f82548b1700e42c5499b9ce2266a66dcba31da933663f387e90451335e06880c710f93356252824c976b0bf45da48c7935a259a0a2c145118d33463db8ccf8f521a22666c0e30ae1332e55c80d1018e1f0c3c5887c9993086c12a4ba98a761fa45d44cc78dd62ccc1da4cc58fa21f52661c9ad16a906be0d781c70f1533066a581b71a9932fe0dc8d1f1a9a34a44fc4cbd956607c4059895a997707c40a181df0136076265cc1b103ce1e2a5b6c18916da2bb265bcab90f861e2c0f38516996b0c2c04e82da99670f543954c3795760c9c24d4c3584522ef43c84b0d816a2ab462f8b0f06850c9619280b5986a30dc58680b515591aa66958d3f18f507060d281c10f1506260c486a9156532c625c8909103132be4818818995b2d04704499b97de266a655cd630e6e3582654c6a30d4a08a2192c32501a62c3c630494595760c9c4a24ca795760f241938722994b050c5c6c3d30e552dd655a881d171a1632140c28108f111a62498b7508d1328e0a4815107550ba618282e905b504fe0a2813f0755247e5588783123d0bc617382f099432acc3ab870c993b2acc353870c8b8b38442e28e1293770c5c6aa8d6a90f738445508e128d0b3274511431191d20c422adc55b1569016e15d805b05850c4627b887a856b2ad427b8c9e84eb2cfc18882b5137609d43428e80862f2cfc18b4353967e0d4a344cb3f0d110cbe59f832e8fdf2cfc3f742b9967e0ae21a2cb3f06891ef659f87bc86af2cfc1ab4c9f956a28ec2c44c9d96d228b264dca3115492d362988b4c95130f8c5444c9991be02ec16c4bfb955e13dc5fd4c97956607bc20a4c958162013c3a24c93816614cc4b54c91920618aa647c431048532362f78594991722cc0b6823080ab013402a8658991328ec4198a26990f0fb426c43fd90760ff2642ca85108a288a500cd590d6e1b1450046f7883e133c37b49b193622b64117433986722aea5eec4b117b90f061e0844d0f1d320e5968aae99032aec1e9814307692bb65598afd15da26da63fc7bf113613820adc4b90ef6056a63ece111052384a63dcd571a3e1e8a63cc3d5079225725c7cad9171d05a608281690c7925ae4b58783155931ce3f484b710192e1655c877f170a1e3a638c4b11052203a637c01700220eaa636c7830bea1bea635ca3708b131a655d89b5160a144a2f0c5e1155d319e55784ef0d5a166a632ca0512d9318e3df8a708ebb1d443ae8ac898bb17c420e4c5b8106157262cc4b10cfe19c25cfcb9f1569315e54286a716a52e3e4d88b8e98ab19fc24f8b2498a70e9c60d850307ed314604d8aac989f13dc2b74b9f973e0ea260ecab511363072626cabb07a6050c2af4acf959e2ae2624c091017a18442ea85ef138d311e5428b82859b1ab41664c4581062f6a621c6ab0d5a08a2307c5d90dfe19ec3074c178be617324c6c98d12b52cde60b8b37116d2cfe6bc87691aed027e59f809f161633b204fc09f1a092c2e67b8cf916163392620caaf1472166a4e3c85d138d30fe147899c987b257461dcb8512bd29be53784d6987302a42644c3387ce0f8c2344c318a1625c2115c7cd04562032617c9dd104a203a4dac3331369025e04b82ac8d531aa455744ed89da138a5bcc88b16f22232616c8db05b130ae485890905ae02cc5564c29829a0762613caaf14761a7c12c403f85d6086c01f4bfb955e28ec3b286ab17f5309655980a903be133a611c1f503e2088c33844cf9566133c20f4c2185ea1d624d1c9a31565229642583f881ff128c07f4475914a11d260fc67b0bb618f260ec7b11039306e1d382310f86225207fc0ff16490bc61788ac698330bac1704c1789e6167c2bb4af9946e21f45838b910bb62be2588c335066e2f7a54acaad12122a52579c4a10af11f9655981d115e6075a3f1c7e50fc6352c6a68d431a6e2c4469a4c159472257a609caaf147204b2095c573025615c2608c0a90a961d0a607caad18be2c340694ae1821a04042c948bd8b622b82416caad117a22ea415c4c11592) (ReplayFast.packedGroup 6 0x1b2a534c2f315e92246285889091fb0da4689478591fa29a43c287189bb71a7c644434d8672289a111c2230b210c761a6831c934326841184b7191222dc4447424589ee1d5c1224dd981320eb245ac7cb12122c6a3d3c7a7116a0c5a6ebc14507692cbe0628b2e9bab39b41ad4d3b813634ea6e9cab317be13326e8c09d17a9309655981431849373e5f28e088bfb39bc1ad418d831a17f26e6c2350b1d372e24082289b9312c441489f29b8f1eb457345d18d32263c36c45cd8ba217326e2c165074d343605b80b90b1e32020ccc7570d4e327434a8a090c3e06643c643559572297c686433d867a0d526e1cab90bea31ea3cdcab30d4e1d5c3cd4dc192160b5a282caad0a0a164268dcaad02b62d1a0bfc17f1a35346668c823095472a8c6b54dbf96e21ac2067caaf0d461d5c0674dbd8eae1a5269dc1df026e34ea6d4c0d30d7135c670f8cc69aa7393c3e84d27851e344e1758af49a0b02043a4423f9d863b4c7738631047e0cf468283549a2321f4479431b85620c6a63ecd9d1a2a31f43db8ba5199d2a5655684b90f062a52682c4c3098a3b8477183931d761f7263dcab914d61f2c5c2468d9cba39c20bfcd3715621a340bf8c7a98932cb42e34b9f8196030c5cf44ed8a6a13b25dbcedd171e3b7a04bc013002a025a3f7c0c10d6a3122007c011001e2eda1a8c7ef06a10ae615c83508fe31fbc3f8447385721fc21a6c47306990cf6239833c8ffb34143fe4d039a0a3922663cd051c8d0c0e1818d12813f027c689432f9ae20cba3b9cd031a211b0e3b98ab488831b0c2204cbb998e2aea605c6a7181532964928d268a9b15346a94c57830e32ea611cca5157526d64da8aba96c3152462b4ac581962d8204ac1ef1845007600e80948d37249c34d479789d61e5a013c02712162b1426445cf8c22173a489c91315591abe35789270be6136a016c14100591a266d486889337396c4cd4dbb895a0c626dcc28f05de0b624c3c509130d291e4788a4688d32ae4234878d14da17ea67ec0db10192d0e5a18688827304e467e4db78ebe1d4c2604db584fe2b7a6bdc6990e99016632c8059035535565338d7a997f35543d346a9997e1aa26d9ce4f1cad36961d3887d1b4a08c2597caad018e2cba335c28f05ed0c5e33583169b6306245134daf90fa1e3229bc5370a7608a2072c0e5045136b6177836905b136ae28085288b332ab42dc85990b791e863c4890c8a3b14743d0458d91f631ca17ec2f505fa16326d4cd1f1685363e1478c188b4736a455945558b4616e42d285eb0aaa11a24a4c9491b1d36a60c38cbc9b4f141c2474da58f861ec43c34697956229ac28587830bea1a5a68ace1d1a2932fe45a8d54981f318406949f1981e0c944f88c4a82ff14740028cbf02fd00b6057802c9a7707dc0ec48b58d8a34da3d4c7a90d1106de6a58d4d036e34ea3e0cab9135a1f043c646bb916a172a346cd371aaa31ec3468ba48373352c6a68ba5037206dc35d4da39a9635340dc81b706c936863438ed490c738444118e128f531b343d4469b8d36218a673ce111c2631f46734b1d8f8e2c6a346c68d0a3915d62ba8570951f345458e8a8e9adf35bc19749b19dba26c476f4d019a0234426cfc27716c5367670d8d149b370b3c43e4d99895e203a0b8c1710355334628e8d2a8d9b14743d144c38d9a130a3e7ccd10f9d365e70d8d151c85365643e84929ad735ac18b4d938a3a34ac69f4039807209f41284d9198962ab462f8b0f0f492b7e12a8adf04a5363e4a5850e9b1b1ddc5464d8b9dba273476f49a1903e2682431c5f30bad0266027809910c536262ec86d49b0f08a4430c50710c136163db87ce9b0704941184d8185e609324b4c7b112d135fe16d84c91841191e5578a4d0c8d35f66a586c71a9919c65ac86709af71df438c4c0b9566062434f8c0b082935e63df880e9aef07c405984149aeb128c2d086d69ae7242c4cf4c65921231926b6c2d3046212b43744d69921634f26b3c7c30a2d359655980b313712c4e33d85d90c7d1ac644f8b1289db1ac42764a5794ae2b226afcaaf149a2d962ef8b649abb02cc4d14d5b8cfe128c31c4d538a7a14c44d18aac9a6733946994d51824619622bac1030ae9353e18382e705b5033e27b8a4d019d215e29c8b3d071a215a6a4c2ff11d20b62276c50909d934ce3ce8d329a8f12dc1244d41905e267a69ec2ff11d20b6a42bc7ad10ad34ee363822e9a731f0c4d6878c98d720cc6354d338dda1472486c90d0e3134c606280cb0bba2c1a463c7b1118d349e3d687c70f21349660e8b9e9a471eb42c44d218b8e2dce0b28b729a3b1eb442c49e793ce11345164b47955a1dec54f4b2f8b722cbc2568599968e16622f6cab910fa1e3426e87c10bda08c268dcd4b1aa9346607e810b0ce12a460b28a9099ff33fc2ba4cdd99ba0b8268bcd171565011e3b486d6805f00bc0234d1783b607a40eb47bd8f7a1f3a2b7c0fd0add33a67228e56985723ec61547978d3a1e5a210c7ad0841339e40f823099c70bc45638255010a0b8a59fc7cb167d084e1038212967f24243ebc50b14d62de213ac7d7098502d66738ce3016a09d21a9cce7016a338c1a94aeb99c602d457547cf99ce1f3a189cce3016a2cfc189466b816a338c33547fd99ce1ff2263cce7098d091e05a82468f7b02d467187bc8f4b02d467187a48c5f)))) (q (q (q (ReplayFast.packedGroup 6 0x2c263b4875703a10666297819886070c0c67b809f0506334c5848cf8808312940204a0b9d022ae23d3c7a7155d0c5e1a783168aa73b44559434f869e154a0a3c011028d019655c8ab10236069c0328a0a982f024460b4de381aa378a573c0bf15cd0b7647d82dc8923124455c4dfb9cce2aea58fcb1f157537966f28ab29b7b14bc7304b5d96ba2aca6aacdfb15592e7e6de8ab2971b2e3455d498787a62aea41ac835130d27864f08d54970303445cf4a2b94562e0451246f38de62ac20c6c29703192d3e5a78aac8ed71dac72844ed906a13b2430c83510c122164428e629a2f2acc0c38d1682d7048c0b586729e0f07d43bc865889fb2acc4fa89b689cb139427e4b059576135c58287229e0b0f24391435b86b639b473786bf1c761f42781c75b1d8d379e55d83c91975144655d8de7144a2ae419c851089d32aec6f38a2515720ce42744f019246302274dc2c51d353bfe2cf8bc49dfb37d427c46778cee08c2620caaf0bbe310c3b28c409df72af41184a5194d6294277cc23b0e29326e51a8c9a9def25d44454ef59666135a5faca5f11292c067788a70822f2ab42cf81170b25220e1948bf48e872acc30d874287231da43ad81d4871316e4441438595720e245808384829f1d9455740e5829e039216ec90b12120e4416e4995843a0aea442ce6505962652441c883110a164a779cec502d13bc63df880f103e0952777caad0b7208c428085929dd71a9c51c8a2a9dd31d6c5f186369db72abc51c8a9a8c132abc2ef869f0ed21824082898e9db308745aa4ed5956a0bbc03a82ba9da307c44fa84149d970f4c58a4ec98eb6184c5914ec78c26307a762c5df147222ca601ca85108a2c5e6018b87162d3afe55d8383066a089a75ec6a71cfb28e45134e0f870639f2225c44b1c1d3ae655d814906820eca75bcabb07920c9c4384eb5955e1a9c55785df0eaa304a0c6c0750319390647d8a5f0f9621144ed4cc98bbe28e44b241c3879233220d8c1b10386203a2eace41155d0e8e2ea83a29d672aec1ea83b48f0f07043c34eb18c2e0ed2757c3e5066604ec1d94ead81ce0384041890b14c6211444548a7914e22bc5644eab8eca2c4a754c4bd04513a9e0c4818707d13a9634f8a6107d13a8e35f8e3a9d432ae44f18b8489c323ec2704e9f91f611da213c8fb084d3a767378bc695af09a456b859a9d370b242d84e99939e18d274bc8ff07f12dee5bd8aae9d2b17ec3bf4e919d222aba2c5c3d30032006c2c54c158bbe30523ccc3d90452102c3cc455b956a20ec2ad405d80ba08ba749ca3910ba28ba748c6a70eaa1942747ca39108a11626a2c76f0efa0c525f5cc71074d2e86096870504611b1e5578a4d18ce217200ec6c70039051e0a38bea857b2ad45d082bc940334a45988d4514013a3609185f50cb1370e55c89e31b852d96557876516c93a2e29982d68d53242c47f82dc8aa70c943ed8ced1a0234ac2a986a9155d3a2619b8335014d3a1e1778dd083f32ac43bc81f89d0b2aec1f283330dbd3a0606289af1d021d02741caad10fa366c2578318878b2aec09d83df078a1caa740c15912c11e9e31787a6968734dc5a148979212140444b4e7f86720c9c5134e7d992a089a27ec4fd09c51d76309847d0eb939ee55784ef1abd224647f88909cef0bac5b34c8594be321242dc189192e216c5584e7595662f7c4fa8c969ce3298427f86fa9cd71f9c5ce4ad187a62b42734c54b0152118a6bdc5491af5399e0a6872a9cc31dec48e4e5f85fe2bd260bc3d9182d0c6e0fb831a9cb310244c74b5d8eb62d7267dc3ab19f535ee3bc8d7a9cab04142424cc38f62330a49ccedf126a24e2729c4c70ffd39464e88a469c9b0bfc6924e4b96962bfa13dc3c304f611ba58fc013002e2c7a724c2f307563742533c00315e12436533890c963f0d0458f4e47814e0b62720c4ef0c8d38fe3aa85df0c7938f62ed89af0b9538de3098d5a8ba313d42e8467994e219e26e3c9251b8d38d6130825292733b7c6c58939020938ce0ac863a8ebb1d7431f46b194d61ac2718c3d50e45359e1d38d67046138be27b8646890b21f44b288c7090938b657b822887fb1a9c54283fc9c570c640928d9a969f164c5a7846c98071acc6014b4d99b22d32714c14d077d38960fa81ef1c4930163538c04975f20cc5d74e27814e2d22712c75b0a5e118a61dcc3b18f1344e0a68d131141388e05382f305c538763538c6a9c37242c1fb4dc58daa18f40828dc49c33152434c87791141361e1c68d869c2f2abc3aa84f70c8e1a9a6fac1511be9380655881fb1c01385677686308217128c36b810b164927164e28edc9c1f11142d84e0d86120b6a555c9b3155618ea253c4a70451381e283888a9c0721f44874d9b935226ac6cd4b8d82762e32700cab1089a048432c4b3b9562113459d47438eaa32a43a149f993f235aa6ffc79f0dda34026fdc77905492b9e1ec8ae69bf3274c3914df78c2e135a58fc3ed163e37d426b4cfb861633ea4aec0cb01aa176c0b4895c9beb05241134def860a16c2029c05310e937b619387229bcb1a9c3aa8de49bd7033c1c64de794522e245124de58e862d3c3654b5d8a7a1d0a303c7010c0d124e3c68b5d0925378e06285dd0ba137761928ddc848b09145574cef950a33ba1f3c3e71575378670f87fc9bbf333c3628aae9bbb1e7c6804d1396a2) (ReplayFast.packedGroup 6 0x8dc0d7892907760a8455c8a5f039a27947428a9f0ee2248c1aa848b0f96242451a84c108ba0a8455c8923046e07344f28355146a0eec52f8e85153e2ab43b889a909161f2c484850108ea223222ec2310c0236621d1c237035e0eec1508ab914be07344f28e85155a24243e584d7157623dc2578eb504610a8611b897d035d072e55684af038e203c393871b0212043c59241c7955a031c2578f0f101d071655685010b2e04cc44641bd843a094a0d7c1bd039a08dc1d983e715760eec68c854b0e6e1cf4396871f14f62a040598c81155a2c8c75983b5035e0f8c5a3890909721efc45f8955101e326c48d41bd839a08dc1d983e70c260a8411b8abb0a96324c1dd8d19039a184c1d983e71562072c0e283e301662ab45a389090ef636f425c87bf08ba19b445f8955101e17ec0e381bd08a61c6455b8c9b14362d52150cab914be248c3e080b31a3506be05983bb0a962ae44918a5f074606bc69c8ab901662ab41dd8237039a072c2a582310b321394259822900021f245ef8b8502461914150874a8203040440b4e859572248c3e04e0795760f8c26b4dab8a1623fc2044cb991fe29423a0c231131e140c37d43bb8e8208dc0e683ba8e832ae43e589af0bd6278c24443bb9d662ba47814159957226bc06580c514be248c3a0835502b22aec1dd8b0693db1afc4f64b57908e381a2f3caaf0d4e18122e6c5e70b991e1e73182c51cc908de11b8aae89e713cc6d5427784ee3a121c4c33517a106be5568a5f089212cc4aa85990712134c0d78cb90f0d259e4b38b5712c508de11b86a68c83177c3204e8b87da2d2a741c339190a2a144228e8a87132ab43e183888ae7347c3d34237867207342a580b9016e02cc5568abb1622163c55c8a3914be28ac513872d14f62a0411b859f09a6243c39583e71d0508de4258d1901662ab42438b11015207342a58237157228e43ab833900ce15cc1ea8d31121e26b454f45738e5615cc1f384f11d0508de5ef8237045212d44aac95515593a0e55c8aad12123a0c1aa4217842e2b7a790c8a71cc9346605b8d1901721bac55d42a18bc20a8267fc3c91539094612a82ff04a115ce2738cfe84a30944252846f0ae52da61ec8b689e3f13ac5d34dab8b3e227c6d54f1d81a2031c06a8a6b1acd0c5e68f86ed062d34660e68abb07920ed25f9cbf31575056e0ad8d189e33023c0488cd911f62032788c1591e213c5e30b84d69e2305743024f0f824a0c6408682308b5b16b42674eaf843a086c43e892312c13a5e63e8cce9d1721e455c4e1390a6214430d481f9c0a367440f8e1298fb35f463e46df863e1b7a742c21704a5082e406820b102937b63f384269bd72ab44848d5490d30a3c4344d5195760f246f64c3b93a630ea63ec6c5174a2ac40018cc1045d247e1b482eb18f91f5e33f873b895219ca39ac4ad0cfe0e8238ec83312822ad20a3c189030e247a052c0a50066051a369c50b14d63a5a236caad097224243c1850b08d91af64228b688d370b6c48587d68927124c55c424383c6090a2ebc2290f8a30d22a6cabb068221c2274c71500062212201caaf147613dc36943eb83ea1ddc20f43bb87aa0f9c1dd43df874e1efc41784e0878b21745ff430f8fde08a20edc08117f9045642e8a39145501ee039807b0e91013e0ed811515621cfc58b804f15720ccc1f283d31c51076e0ed8ab51065076e0ed88d90a960a4c17b41db83b6013c7578ab883b70454558873f162d045639a873f0286076c0c38aaf147213a40c387350e7e045429c885d1e1d076e0ed87350e7e2abc29c85351472217451541db809e2ae439a871d0a96050c1998aaf0a5e2ab40ed828f156a13dc51d859b0bc2041c78e41db809e2ae42a5852f155a050c2a681fd03de07640ed83e506660cec5ec8089061e0c1c745430f82860f44742416787be0fac563404f9e22152c78c8187028607bc0ec804f0682041c0b38870809f3c442a58f190a7214d4454852f155a050c2a68f1d05b20bfc35e81430a963c4478c8aaf030e14bc556854d1e3a0c3c0a1854b0a5e2ab40278a98861f0b5c183830f078a2abc39d84031e22152c78c852f155a050c2a681391e2d100e59e869a878b14e429a88a903de07640ed81e10e6a1cec6f5818703de0f145638445085a100c2c78449010235442eb4deb9bd62ad235ecd27155e2ad427b80cf149a215c35e8b3c9e3b0eac0278a9896532abc2788b289e37349c55a4f198a5e14d429c853d1562152c7888143155a2abc39d869b04523c5c0278a989e2f2abc6938ab5106213dc52687ad0b1232046a48f1386820eaa788c9230e6a1cfc787caaf147228aa255c5bf146e2a1c1478ab48493127c25582489e1b184c557875507aa3ad42ef8a710c793c2e25b87e90a76185425082489c2326e40c484191cfa2aba63ec0b317a92da652f8c0916d2288a40fcd9d18fa207c70840dd84e609bc06e4d53978e354c7374f09955a225c28081330b2536fe281889f14c620cc6df8be69da30c5445382bc9d3f186c31b4e818eee1452733cabb07ca0ccc1dd4c2195760cdc26b4a6d994613e2488c28f1d0d122e4ef8911091513ee275822889cf12942bc44e389ce13ec271445388a629b455c424d984208741264e61956a030c06583a710661d8a67ccaad0a6223fc2474129826604a45a74135826a21f267bc0831d3d)) (q (ReplayFast.packedGroup 6 0x315c66982831c12053427c81871b86012a08ec14105e602a416c829b05322ccc3358ab51a9e06140a5831b075a0ac455781dd03c63ae42a6864509ee177c5268167089604746af85c70376069a0c2ce090506334c62b8ae91b862ac20a0caad18be14bc06987db1bfe3824669896b11d62ac206cc0a905e619140c280d318c2317c06c818501a6317c0e481f118c21cdc39e80a9150a2aec66f814d1e52026442780d717f23c6c3ad843717f215ac55a8b3506d615ec2c18ebc81b338241418cd300761c5c0a08bad01b11c5e704828319a60614069871718bd036606c8a8505b51c5e0ef80a905e61c5c0a18aba8e2f1c5c4fa8a8505b201a4640414b8066052c64a41c98e6e02a40c18a85157602641b58bf91569061605482f30fb637fc4338e0919a607240c1818500762a1416c8ce1171a01a40bb8baa9e5f034c3ed4b538d4e2d4c0278aba90cf1f6c6ff8e0910ce334a322cab11a6a1b143224c6d8a1629ac6364f2d8d3202f430c85d3182d13ce38084f29e4f002c69787e29e471f2c5fa4b43955e13dc5bd462f8c5e2d0a593c31f1e5a0cb239ccb271e461baa394ca5f0a7a14bc29a8539155a0f64394872f0e723c9c2248a2f146e349c55a4f278c3a1ca63948f2f17f62ad25c5c9e317b91ca67978ab5106614d429c82290f5a28dc40e889f0e522e2c29c853504522aec1e98f31082e0a6c7934f318a6a14e47978ab5106608a43d6854b1a920ad45574b8b97223b2443e4729955e14d429c83d91e5e2ad4419853d1aa20f9c61b87cb14be152c5c58a3b09ee1ca462c82d3074e35fc4858bf49e5f14f42a5828f05ed3cb60af83548be317c45b546c38f96276c55a8c1b0d86203c2b7c0fb0add3cae50189fd0de925664ac8dd0919f242c4678f2985e60b6a793c001028a0ed2792c5eb134b04044d24ddf93c6316416982309687377c5a14f2384362ed2790c41705b1261e4c383c9046d2f4e093887c93ef07d40f7807088a32ad451b87ad13ed01f655d8327190101ce039807d052206145e940df88a2037a350cc430d41399e538863e8c3f2acc30f8b9e9c572aec1f28b8c9c0320cc53184ca95cf03042248ae69a3334642a584628b2f031c06187770bea165a6e8c03d007618da40bca4d102d2d4628588ff11151b2e3658b51066110361348075193e2aba089c11308191c1e18a8707074d0406080880c9b9b0ce41d945219216120c3e584490a412a3e5478d9c97632ec455c46df87ca1b7a6d3c013001a0da417b4d0b8eae13dc6854d159dea2aea678c5f51d4131de19984288f6f367468a8ceb0f6d2e661798dd097132aec0ab851296b3061c3cd8aae967708c42ef8a3910ba22ca3d9cab510661eca554c84d162d1a0e2d18ab08ccb02b45cc87488ca7297c75e4649813e0c0c14187db19ca27c466945779216240c17043cb922e2c5219dc6eb079507666d38aac831b0ff45c48cee82f32aa42bb406d98b22d645ee404b98ae05340f7809b03b22bb4309804b149e1da40a686530c7a274c7338e2a80972bb40a6809900960fb470b8ab5031a163c1d9404b98ae2bb4309814d03de026c0ec8a4f0ed22abc04c88fb00da1924341865300961f2c0a684f9170a297a036c63d13a6399c55c87cb090201b4332880d19b23734759406d95721f2c5c28a5e809707bc0a68ab907ca0484199844d1c022cec0bc833b00da01fc0258cf098eb1da43aa81d48b6b0c2c059828f05c503de63b8c7501ee16d443d499187aa0f4c3b289909e3303546414603955e1d943014f0d93ea3412602c833180924361b986588f03277c3c08a831219047e558844d023d3c1e25684d08b3b12e42ce4f0385e632d277cc143099d38ae4f18ab89c1333943768cec8b5728046b745298b5614a2645cd1f1401172e64585ca91f323e46db4e0393a6170a6f1c0e301f218ea44bc89f112d36ee17f82d898bb2ae462e879890a70f6c1f08ac689c7214c2714d339a661e8a2acc7530ebe2b22260cab909821562659ccb31575366e3e48c34910b3be44424d9989422c92639c7cb13c631ca6aecf211cc52e5606d8f188fef1f2c5ca47f38fe61fdc6758e0881e303c45564d5992061f1c66c880c8d730c9435c459d921216726a1c75709ee29346f1417f82fe35aa676cced1a0134e61798e469a370f9c78b4d09909e21146844c8592463212468c77711a1326e118882903852b4e03a8748953f049c098848e946b050c0598c0b155d12fe2dc84be943707a40f98ac6902f249456947bb87ce308a336c3e70cd91eae559877b0a291c7e6ae8ab28a1f2ad4417850e8e3723ec3e2888a8e331eec3d58c348cf319fc26846459a863562307c7750f122b222f1c5e90c1d0a9655687830549165e30986788af70ce41da45058b1e24a2244cb111c0d117627b857a87770ce41f3836f0f190e8e7158aac86332ab418c859301063c1a17cc5e10bc62e1c4b142a1935e17ac244423787aa2abc7628f0c839b2ab443e8d9b1b75072e55687790a0906be3ad8aaf1952177c275859a827b248c5578eb51472380a079c0b3077608dc0e6854b155a24241508ab91246297c4f28e8506aa0be454f87250e361cb41d1845d08b203cc11b81af12520eec1508ab914be07344f28e85153e1cb4392892308ba28ac3e58aad12122aec2a58d0d039503ce77780f3089204f45d0445d955a) (ReplayFast.packedGroup 6 0x5f469389870c262ad412286f9066208640b9865f042627ca106c1850dbe126455a881d0536184c1d38b530662356c1068d4488072abc3ab86a71686100c72f8440893302fc060817d0dbe2bd417f82b488e31f1c49880930182102c3f3846b93c6297c0ef88fb1e49108e5308470850b042c142890b11f60a8604e8f28850b2acc39489e30f8e0a8425882851262197c0ef42858846285c5108a0d0cae0a12211c9310f8e0662150c10b13c624c43e380bf018220344078cd903361b7c5348613156a2fd423b81df113e06c404181230bea17dc0fa855c8333278c5fa847703be0d542f5842282eb2acc35388868217278c498835503322ad43d68a3700122ab43e389e3054202fc25c869d000226b4085817519be0a6c5998a4f17e638420bacab30e521dec24586130b7a23e4231410b935a066455a8a3710661eb440e8aad0f8e00244f184b905420004085829b12120e9c5a3880f0212043c5598b33076a2644557410b83322ad441980bf13c62ab425c869d0216242c17082ff1bcd042e4d687c713c60a8455684b90b06066455a8a3710661eb440e87c713c62ab425c880f040226a400482a1012611ac00081871902379c6a488f10a6605d455689ad0b7214cc05b80f31176123c59981f50caa108c0eb8769021505d670581750931160e2c18ab29c233acc61e4de7956a1eb415a8aae833302fc4f18aad09721a7400487c712620004147866b05d60b844858b1d101e05f4299819911761dec55980b701722ccc6f38eb3182a2aba0ccc001017e1e2c4fd8aaf121e06641da8db7816e2cca5bac8331949002605f89e300122ab425c869d0f8e0a841a089310002212c52f88b512121f040be8b7517be160c5594b75882e19ac16c82f5056a2aba2c1c77b0b7900263e3858315620d042088419126200040ef8e1106722aec19989e30126077c1aa8417082210641a085eb13c61f2400080091096297c3f388fb13490026385884b0bea2ac452f89e30f920304394866b14d20b6416b8521156a0bd4485887d146e1bbc5ba84b10bf6226440781f5123200246db4e1195662f440f889a31d1a02045994583957229842c14e0b8f8e3a826ffcef5157530c63bc8c3097870ce449183b317862aea092caad0972049407845bd955a14bc2de4c95992a2aca6eecedd13923b7a6ebc3d3077d371e6f08ceb0ff935ae0518b489ab31bb436649339ae224cc675cceb1c09355e05282269a772d845564d2f87ce1c8a696c7690eaa0742646c1f50ef61052585c31f07c63c123b9c5df1492274461e461d8c3a3232192c3251a021dcc58586b896d7142c5b54d2b956602cc0fb84149a27347c55789bb0f461b1469b86cc826b114c681813511192f4e5e98d029a1b23ec4d24d0388a611343c64cc7935e21f41d384f5198d32763948c9c92d308c443e89689813213c6044bc7978e13a4736479d955a317c587879c99ff1b340bd876e870b2ae41f1838499e31da452785c6970728dc4198b82998f2ad45268762992b1d6c28a411f8316047a643c8a109ad306e4ed8c1a982f1b9c5384c0f8f3e2cc25f2c2690b8d2dae4848b78815b37d465180ad05ad2d9635c86cc908f211c3fb4b5785322ccc38f4b5395760f4c6eb4b41955e13dc5268b6486df3acc1b78cb2964f114c2268ebc93f337a46b88933164238143768cc11be233444fc40d381a634043b98b0b1b512bae7978e088fc3334c3768ddc809f1f84027404b9bd2012a02bc00b0f3e1f8c322805695cf3ca4693890b16f22ad2505c00b0f3e1f8c59880568333066455949f186723842123cf2f048d24ce7108cc691d7388468147fd9c421ff2433ce1f1a051fce5f287f2906b2f9470547db96821fca3d3cb411c150cbe6ab832e8f47355c6b54303860634ba04fc09f1a591e7e04f8d2e8017027c005476f95d61e8a3a8caeb1a550c96192879e8e9b0c943ed40d381a61e7a38cc3d507ce1c8a2b9c71904510d3e1a785728e3b032c505471b82a6344a38bc339164d1b7e66c8d268d6b0034786433b86762aea34ec0c11ab1071e06281c6835f023c0d741cb9cd6072a336c31f19fd175e66c85d68c930d3c3d345f19c5e2aba2e6c6130ede1d443a645ab926617c22c1ccf1157115ee36f8aba8a37210c38d44e38a86138a225c3e50cd90a861508ab887bf321c55d431b81aa0f7a15cc8450e39077e5b58ab883931ad460b41bb9a1a2aea0d3c51b155906160498ae682ef249c2e640b191fe2d5a017c0b1005d059e4188dc682b71a7441a414b818a3c62092c12502b5050647f8bbd11c104de14e8bbd14d1047619c892312fa2ae206cc9231d49013e3f1804e80d3077c77c40638c92358c7938d2f057235bc68f8a0080af35bc15c404f8b560ae2025c04b013e1f6c0698c610a46012c04f87db01a6317c1818ce503ee0a0c6698aaf00ae013c0698c6116a5015e5328aba809f04dc0698c5f007627c469d8a8519022e3466f806302ee01a402b8baa8097002c68f8d2d0fc611cc3f88d631ac228040258d611ac60364557404b809604743598dbd0d661d6c63080d30fb637fc7048cd311a2013c55d411d95622abc3538141155e1a9c08e8aaf02961a9c6de8c6101a637fc4338cd313ea2ba464080691572321466f41419c1236f460787da823b36f4556404b95761d6c08e8aaf0c8a061c43380d318be))) (q (q (ReplayFast.packedGroup 6 0x1a2a02ac93101260304241850110fa2d52026ca39155d011e4858003000e2ac400489310f8e01341a081490316041c02385e1101a066c0be8eb3186e0be44af89af13f61612026c055000200240038ab10046242c00181590f8e0a3c69382f713c620340be8c371262000402680ad121604a428c40ad90fa1e344fd8b5480ab2ad404980c10a42002461b87ad000621f45c8404d95623bf43098121089a389402a400393c6000a023c3e71d7101164ef83e700021eb461b8eb91722008c02280cd082e328c4f24045829e1ca44618a7b1ca1008e559814d1ba5000e0118003156a28dc091817d0336001c5588159001224c43e38001021a03f4407890b03d6168440e8aad015a1c7c27c8045082e3acc1aa889d120e26a4269855914f6291a022c00102fa24c416b81850e15008e2518003156a001c5588009008a1ca40ac812300062ad40cd87c7008e0134011889917e9008e0048123186e05f40018ab5172226a40ac8007156224c401183d5182a2aba022cab3030e011202ec7290836100a026c90b054224245564047829e1b5a011c9310f8e00042a688710832104420b8333019a011439480230dae2ab43a9875f03f610ac74a88a4808b01144db40238e52122c36b8753008d000e0ac800912621f1c000828f1a4e0bac17b8aad05c212bc485880f104a2084084810d0006008c1ea854d10e203345ef8333156614cc489848b008e1b5a011cc37012602fc0608aff0bbe2aba001c7c702b2048c14782eb05c2242c6938aad095e203c414810d001230dc0be8003000e24c4000802307aa305455740478ebe1302022cab315da2bf405d804680470a3c17582e112160bdc6938ab10a9a21c45b18b1517be101c20c841100462acc2c78533008a013418c82bd0352046402e412382b21f1c080890b16ea2ad41478c18800f001c06080930891001e00480071566053453089310f8e3adc27c81730682063c4f28eb31aca1dfc55681230e96178456a8ab5051e0bac2bb8a5082e7001c5598159001200045ef866b156a32940b98d65155e106c24c41738f8e001c559800102b229845ef866b156a2dac556400794c2056400489310f8e000439480070d661ca45308159001224c43e38d27051e0bac3358aad05c2122c3bc890b01e605cc30b875b066105ce4f181c70a4e29ec27c84930bda26a44d58172800f2ad43d68b83146e2a0453d8eb7030a05d440e8a370eb62e444d484d311861b5c37386270eda001a0c2c34102923acc75b8c15155d05d60538b6b1bb22ab20b9c4ff0b52069a0acc0090f8e024c060840b02b22ac40c28173029a2acc3948a8502e905ce0ac8ab10182024c205800912622abc51c8c4709f205ca0c2c1890d66359465c8aac82b300240ac8185029a2dfc559418582b2280c47d8e410f8e1f9c0048931030a00041f38eb91ba61a9c5574185820221f41aa8333153a243c5574159832a297c3e387e70182024c205800913fa2a140c28ab31d6e25f4497814d02b20f9c68641959d1e2aba0c2cab3029a1334000834117bd05d60508aae82e70304049840b00122acc0a68ab114c200040ba83e707663ae40b986d3155905d604980c1081629843f389310f8e1244686417395662f444f8410b81260304224400982162ab40048ab30e522abc3538b6f150a349c55a8bf882170024559877b0e5205d455740cd85e6391a004c9e302162ab425c8173001206240c380cd15622d142fa843e8013042c55687c7001220cc0cd884f156a065458d400982162ab4484818503ea02fc4f1810b155a12e434e800906661f1c58e880f02fa10fc54989971306276c55b86e91e1e185c05d8bf30cd62e4455a417380120ccc2268377156217d44258172832b0bac2bb418582162ab40c28083121211da0c2c9e302162ab425c8e8d030a1e0c21f41859d1a042c55680090666068c0b9c9e3097224c43e3851914be242447981e71e2e276c53886728217297c0b98ab103e2061c004844d021606540be89e312621f1c0c28cf71d1a269c4d78d0c830b042c6938ab50f5905ce085893114c217d44f187c7134e06540be8ca5135e2ad46868d26821700244f189310f8e024c05f80c10f32042c0b98a61134e212c0c286df156a066420d8499155d066635880b313c626b443e8a710962165c5c5866f0c2e2fa20b9c0bf0182042c059833313c624c43e380011096297c47981850dbe2ad40b9837d0e463c5c6538dff07aa2f7414d8e3d185616120b9cab103e2061c19983a51666268c1da8bf307a608da085c0bf018202cc19989e312621f1c0008123132e17d44c185eb1562340c0c381f1074a2ccc425818513461b7c08583b5156a0f4c109410b8bea2ac407981f11d1a17ec67b8dc108ed002604980c10012042c0b98199021608320ccc449012602fc060879901661f1c49889e308462ac40c381f100021e4436f8ab51902297c0ef81230bd606640598ab103e2337c62d8ae683330e441098c2b1a9211dc0cc86c3010612c4134880f17fa246459987291345084e0c380b303e20e44209829b0bf62ccc44789a31d6638dc1d3420d832a05f43e38931194a2ad42358d2682e7042c00482851262077c2f589e306aa212c2388ab30e52000405f80c1155e1a9c3ab8ca113fa29ec1068ab30e522abc3538ca114f62a043ab893103be278c1aa8471043a) (ReplayFast.packedGroup 6 0x2ae40158539115214e455c87cb14d61a6452684f70eae1abc2ef8b3d10ae0e3436c8809100a067c370888a80572aec0c58ab5157203fc59f8aad0f9629ac6a186990826199c3ab88a101b625bc07e890b0ff200ac6d240fd96f204c46708175171a03f409341318d32293427b8ab90eae1abc2ef81310bbe0f9c4048cb308b904c636c86e118f5049e1f385ec81ff062c55a875701fe1a942f840ff9576062c55a8c37149a104c55c8757026214e445481390d461cbc654838d04321eb407f81268273062c55a87570be104c655880db0d4d049e6638b5481b7036c33387570cb60cc206dcabb031630dc2098ab9029a03cc06d84b5095e04e409384510261049e0938ab481b72aec0a6818b156a30dc2098ab90eae2ab40b9873101b604c20b9c0f31576061c0f78c29029a062c55a8c37149a13dc2098ab90eae28740b98127043210ca09cc4b5156a1d5c10c80cf1b0d036e670813904323c4c06d4131956a1d5c07f85df02621eb44188cc7124a1102098c6a3157632a406d81fb04663c4c759412795721f2c52684f70eae177c36c8463024e0ce449289271d6607ea093cab9198623d41d382310262049c28f823705b60a7470d44638bbe0f9c4048cb3090211760b381fa88a322a455a86190c3611041c687ad198d024e69b8092876f0fdc1db85fa8317062c55c8451031614d433386a508261d5c14782f701e6196c1984451909a297c4918ebc83172ae420984510316152c29c82f707b20a4c52f8ebc8317114455d8ab90cce1a9c450892308261f2c52f818b14be248c1758af505263af20c5caad121212bc4a18a3910fa062c48783bb0e5511462098d2709722ab2220ca4d0f5a2d52219c4b71b951066788812d0461104e55c8410880704b420144118d4e2a14747440390fa243a150ccd1054108660ba8a4d10621eb4670881d158a03f41d340db89ee1a8c3ab8ca90432036c11d8aac844b089452b43a5894a2cd203fcaad013a01fa015c4f70eae00ac0b9809d1a790df627487d486ef0a3c2198bd8802f005c47e43239b3a23aa18cc9670b7e265217cc0a71b710b0e6f8822a847729a411d41079642041a150cd371a7e065419741eb83d61c52142ce630592399212dc6ed1a25063e69b818e84af37c40d442459a6e2ac46f48cad13f224cc3498d131be108ee72f8570846f0b646a482f3178908be3768cd0845737a440f86ed0d99086625a8d868127334404940fd86820cfc07e80fb095e2ab409c8d270e163c4c1d68ab51a92313a109c68b0f6d0836252825283f7186c71641eb8d2235720e3cab913b636ba09acbd3026905ce07e8172835320d4499419b9576391c1958870831f347c4c4818e8333228c3a741959a3e1b320c7c6ed1a25062e55d8a39121e21c20c2cabb06660c8a015c0fd01f600aa0bac33919c105ce07d857882b3248c775414f89863bb426240eb924e136a073cab5043610cc15d407f955a01fc07580e6827f12dc115413d8ef603c2091c3331b29046614782eb17a9042e6c28cc11afa1712083cc7d0f9d030664e8ab281772f1c76040939a7e344a02dc61702ae016c5598a8516b9016e0ab8ab30d4e2aba026c7c7020101166f887a680571d5c22e40298c263632004c00315720ccc00083c9005200ac10d8ab51066013400489eb0f8a298c5b58bf31d622ab45998045053601b4615899f1116199433a86db04d2309a026c003157200a40158ab30c26086c55a8833043a0f2419987771e5630dc1de881d0cea01b41d3402b809a02ec0018ab906660004015804517e500ae0268ab5051e0bac0018ab900520ccc1e4800919260b8c48582f70fce0304049840b1d6227ac21982c300b621a422987c5084e138423c8a53134a276c25d825b154208ec33a822f04ae07d401540bb95662ad4219828f05d60aec1348e90805700ac756405d8a960b62026c029168101160c88b328053000c55c833300022ac45f9804d00ba106c4358b5900522abc17b810b156a1eb4022405d956211341e48333000221a455a883300ba2ad4419861715620ccc000829b027e2ccc559875b09561eb47648c1d103a227c1d38a711d8e176c31f89cf13a22f8c6a280470aae118a02ecaaf00ba2ccc05b8d49056a1eb202ecaaf0eca13dc55986a70ca1015655786a716850136557800315720ccc5f9804d00020a6c5998ab304362ad451d87550d4e13dc36785de809b086c10e800315720ccc5f98001155e156c10d8ab5155e20cc10e8045956a28ec30b84f7056a011c6a48af5155a36dc011cab30d4e2e7a004c14d1539001e376868880070024498800102b2001c0018045155a008c0228aad02b2349a011cab50f5a008c0c2870a80472ad44198931186e28dc3d68ab103f6000452f81850046376440e8c1d074e017438e8efd02420e92023c2ff05d61622022c0bb0666105c00180071562056400489310f8e013455a883314be011425c8046808b0b8417f845110fa01143c6404d81760c9c20b8119000605640268a3705d60b8448580548177041c00180bb0011013608c8159156a0a3c175804d05c1041e08c8007156205640048001012602fc0608ab3004605340c38341020e1784759887107922bfc55a828f009a0bac170411982b205f43d68ab5051e0bac170890b163902ee09e8870809b0024001890b009a30dc02a40ad9be6)) (q (ReplayFast.packedGroup 6 0x28e407381a70eaa0bcc0c58c3d043a044c3098dd104a62ad41478b1f04ba098c4378e22822728e40d3818b0bbe039c61e8755039605f408986a502a5044e51c81a70316177c0738c3d039605f404e8aad12121f2c08983e70a3e203a089ca3910e2177c3aa812d0b36181404e8aad12121f2c0d38c3d1bee041431b8e3f1236100c0718165101e249c4c2823102262af20e5c09d116a2ab2073cab5051e0bcc3538ad701cd069e1ea8870831728e42ef875515720f9435386131bf2166c2b5863682b3242440a409d8d4e02743aa85f082a732a40718e9e813b1a9c04e8ab902a62ad404e8ab90822349a0a9c46b190a213c534409d9c562ad404e815302b20a440bac3e501323afc1d94159956a1a9c04e815307ca29a474183b282a705440a4836914d22114238409d830a2ad4353875506660f9404e8153187e37e438d864f1c7d04de243861e812f385c04b8ab1156a04dc0ba8aad0ef205645588ab5026e05d4556818b180638642894159957200ac0ac855d041505d61778cb51222300a09bcab505de025c55881a702b205cc14782dd03962ac40d3809702b204dc0b98ab5051e0bbc16e8174839710a46f5854b0cd505d609d87cb14d205d41e9890118f620342f981ca826f069c55886af0bbe1d5404e8ab505de025c0ac828f05ba05cc3e58a6b0d32026453481f911ee04dc75c88d9173a0fe400087af0106089c76a8ad30b7e064420286051bee1b6c365413795621a6404b80a1034e05640b98ab5051e29a475b80990bbe1d5417782dd0f9629ac47b84d719660ce419f858f046a01d418c89ad046e04dc3938b2902d108de11a8071120a0ac4421866483f3234c2ab8cd8826f025c55881590d5e177c3aa8ab505de0a3c16e87cb0d322d6c09b85d70ab2253c30241a7812e2ac40d38aad046e069c55c81f9156908de22884b50a8a37aa0fcc333155a2ac41f280970eaa1a646fb8d7b182230fa0d3cab505de025c558809d034e2bd461f8293162d069e5588ab9034e1ddc55841a798061d5434c871b09f1025e55881a703f208dc55881a703f22ab428580970f9624241e682a7156207e4556850b034e1f2c48483cd0d321de404b83e5133a152c7448c86854f00ac6f5854b05ed08de55a8b3f1559082e177828f187e0b842a582a683f32ac46e18097034e07e45588699151629b453441f9812e2ad404e81a703f211ac427899c83f3025c6938ab483171de41f2869903f21de434c83330316381a0fcca63147207e445084d71d120ce44a08a2683f3152c2a08545128214e20d3cab9012e2ac410581a7041607e455c41a7956a069c1798aad10c229342a5854505b229b422e41a7956a293455687790a16242411b81a70ac215942b38d431a160e9c25741f995622ab43bc850b07ca025c34c81f90a9615042a282f7187e15c20fcc8a10cda07e45e18cb31d8a343a2b8c29314c614e642e8ebc898b0ce426b42bb81a21742105c09d15720f9404b8ab10d3202645348f29121629b45318a39171a213c5138339178637e46fb81491c7e0dac55a8c7f1b7e29c204bc8db14fa235c5418ab11806233446f8583012e014c58f8e490af5025e60187cb0aee025c0ba8b8d005623da04bc5df0eaa1f2c53582f318061a6404c85af0fee020c284853906663c4c2c7802b07de082c10086fd0daa1e4c3028ab504d216fc04b82bb1da206443d784c48a7329ac60187cb13b616bc3aa86990ae221c41ea85df0eaa3adc179869912460f9409386130eda199c08283ef10fa14e22b8c02b07de082c406820113ca1c6c3b685708b072ac460188df0d322ae40938777156115ee0b984288aef32e455644c58eda13122b8c6990bbe1d5437e8ac9148618122aec8ff0851156636d86dd1115155e284888a86330c644b2454d8032361229cc5df1bf237444b289671486292410e891704a510a655685491aa9072e0e58cd9046a10a229ac22515b511a655685491bd62ac43e588fb13a2273c416852108d21642293caad040e18042808b4e8a432ab43b8882d044a1e3228fc51f10e1043e08786348a3f1d5451c81af0c36246a10bc2eb042d1476779890e8a0b1d543538a8505aa384c43c44ff89462e82276c21b176913860108ce68877100c0968bb510fa3b621e3c80f16ee204a180c1051771090e1e3843b0602090a26dc3c91c51007600e85e689a7263c73844cd9daa1baa1bbc9c51bba0b3c1bb44c58c361b2a261cd59199d13061e4857a896f2934463887d0d7512be3d885c88957219c67588ea893331f43de4493894a2c52248cdf31c0a2a3a010cd4d0296352a00fc021003e1712245c0c3018a339a240c0d101aa339a00cc01900361712238cabb14721a9c54280a1144a1e544968b9c88d7248c32944639bd2095a22ec85d1c0111463538aa90229056653081588317385c450818b156910a655d80990851111655d81910a0910ce6c288b110f510a62c78ce08827087441543779dba3b7c4e28af1139216a2198c3a70f622072190cc8317c908de6188aac84332a146f2417587ca0ccc0ba41fb888a10a20cfca6b0a12211a0c5c54b1b7105d609d8dd682e71ca4333802b024e1a9a09cc70f0bb2171a098c32106ed049e55d88a1030903fe52f8c8881fb147468940db8f6e390a015cab903162ad401586a7151500ae0c58ab501fe13b407f818b156a) (ReplayFast.packedGroup 6 0xb2222ec1a706790b3628382cc88a331f4261444597de26f4201ce631cca0b1c45586ed080510ee5598183192d04e613481388853298c2ab44239cae1a346ea834b04e90d660e48358880b114c52c440398fa1ea211fc841047d0b362a182cc859f0b3c11843d7847a0fca1dbc9731ded07de42186d2830b1bf437940e580562aec0fb80e50d2e06120fbcab3030e2bb20c2c02b15662aec0a681851571074e7318e9b1cc9064656084a682eb1f345a840e581ca00ac5568ab303ee026c55d83d7029a26e41f6819109ae0cfc6ab40e5876e00ac5598aad013607dc0728abb07ae05344dc81d308aa06240c8876915620fbc53587cb1bb20264417819f0b1e27946868cd90be605d463d43ef8dfe36221dbc02b15662aec0a684f915710b265e68dc681cb2aec0158ab301ca2ab404d89b901321112087c109021d03961648abb00562acc556809b156a07dc4dc8191187e053422a8ab103a6067c53588fb0f9602640ba82b10b1e3acc00089e5170a17cc66c8229076e20340728b84876f2e545d942c980562acc55d814d09f22ae2161cde905850b167318e65058a0b244eb40bb9d9e2ae47728ee71dba3b7c5208ed3073a02ea1d1ca5518090d6611b831c86af200c34682a682f707ac3e8834b0bfa09d203cc0d302f601e21a3c909147a120a12ec84104b90c6e375849a848f072412343199336069a180c1a70679081e760820685f337a43ed42dd8f8a294a15dc7ff137a0a9e5e78bef04eb20f466d825d83923b94123c33d046f18c40d340b58cd239bc05a422f9cda0d62112c7dd1dc50866343883e84171a1c76b4209974620fa103cba31dad07e672e8e7283d7396c40d41cb9cb639ca005c00b0fc5072678a8848835f3c543ec41a79e2a09d2091c3390245066e6cd82288317030c15d4013802635aa0bbc3c9187505ce7408ab282b3130455d415381a608ba09cc139155d04f609e8aac82a335dc559414988462ae209dc0ab0d6902fe05f81ae82530a34437412795ca2aea08fc11f1561044e5858aba820f16ac55c40eb8c2e3732073c6ad09c50336063831a814b003405240a7817a0722051c617119502861928750813b0a4453b4097863e0f9426d402b80562aea03cc2471a0101c6263880280cf0e6c4e58ad9020d01762458d9c80a71c5434781ea8057385c0738339013a2ad4177812700e201741f6802b013a2ab4073833f0682029c55a82ef051e1aa4093817300ba0be404b80530b1e21ac15680830b8100ae23586a714721044426884b109e0ae4515857d01463a245408a7b00562e3448583390c3601e41ea8e8b1bea019c131825480f3177c3aa8aad19920c044d489ab0a0216a45a74071824e2ad417780e7064e0d1c194846b0822213c0cd405d80ba04ec09387cb013a2ab44848ab506ae00ec1e98e2b1d962404015880f0bbe20a451c8eaf0a0204a4212405d824e2ad417780e700ba0c9c194832b08d6029c208884f05b1017655a80e7013a2ab402e84bb005621d43338335066e1414713405d813a1d545568127156a0bbc038846b0d4e10444278acd00ba1eaa038c5df0eaa049c3e5809d155a242455a82ef01ce0ce404b833f06820ccc14780cd014e01743c0807102261fa461688d311821f9c65489f702a601e41e381490b7e290c52480eb13b22ab44848977014230341678151045103ae18c896304d208745d38ae319b21d0c30d817701d6061c0828525076d05264ec8aad12122b5c61e89650e4208744d583a312ee028416087710a6a0b3c0a441538fd21f9c654833f0bbe2ad419c858f10d608d403a82ad19b20c6404180eb12f61fda089c071013a2ab40938ab5051e039c1a0833f019a1e0417780a700ba177c3e589090672025c40683ef022608cc01980790d4632a45de87af04a620a405089651471044e19f8ab50672163c4358075055a0c6404189ad135e25cc57081130461054628385928293229c3a740a18f962ab448489731e1221f203cc0330bbe1d5455a807914921dcc10e8253105210ea03cc5df0eaa2ad405089650632258c521826900f208743c9825315421c2448b40a1955a24244d78527105901c604e8aad156a0bbc147805d01ce0cfc1a080a7019a0ccc2ef81270f96242419c809707aa273c4e881490fd230b43f38ca9014227dc480880f02a200cc58a88230a4211a40c3807082a31f9c199833f155a242419c858f10d608d42348cd90c3605dc2934149955a1e0402e87cb12122ad447b83ef196605446fa886b00ea0ab40418b4f0b22081c3b8882b1592089410e888d115e0b02093cab501ce2ae419983371d121a9c741812700a62d22093cab501ce2ae419985df013a0ce43538a39145629ec5408e831d120c7c19b8335012e04841f282ef06d634e41198151006621d40248293196612ec59384cb12be33247628a55043a094c09385df0eaa20a45d04127824e05f43da87eb08ca1fb2093caad121205644f987cd111208243998b4f059e2732089c129111901762a4805c81cf385c6708ab5013a2ab43aa85df034e039c3538a390936044c2358c8512462134425884f14562594459861b05ee15f45408a7b135226ac0b48e69121616a42808667169d044e55a86a7013a1d545568ab907ca25f46fb83b3043205440a4836b0a961eaa073c09d155a039c01586670a5e1a9c09340e78bbe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2410984ab10062aec1f1854502263aec77684f70eca1b0c3298e7914763b3c43b83ff13ce1b9c58883191dba3b7c1ca89cb06c60e640d581e903e60bc416d8e4f060a26f42d88237024e395c0ab8e4306d638e20d5c5df0eca2acc55381ab16463122387cd1d06f119e65598ae91571194e05d8ba90716158e3f38d1c8717310c2024379890e194a190cbe304aa3aac6e489a0842f01b42f18230817702ec55d41159b46085c0db40bb955e2acc55a80bb01661c2455c8ae9047e2ac40e781150466055c6058404822b0dac11f8ab103e2177c3b28a3901662ea41908aa7086e13ac08a4321964610140c486ad0d56302c621885d19b2055c00087b90d0a0da4113837917fa0c841c544058eca0454275865080c32ba43b280b305d60c2c5ea8141060e0a440ab8c0b00c108fe531869f06b1083e5788422835312b433c41418422083a05dcaaf18961d3462f8aad161e01e43cf8ab915662ba466980a10d6e002c6b18d6f06a22c3471d870b19ca2a5437686d71a6e1fcc34484c71be606a4556848715722ba47278e3b1bd2084c72180bb1cf22ea442e8ba9155a14c442285df147212e454a8765090e2aec4848a2b03121aac66c81410d0a310c47288ed14ba295400087c508fa232411f85631d322a9211fc54519f233cc5ef888103ea1dd46468405154e10ac4ee816a8177395c0fc862b1dda38ec7678ab9017608dc11f8ebb1cc639941658113116221ec3874709909e1c22387cdfd1b091c2e55d8ab312fa047451c8a2b03121a7c3378ab08dc316e43704709908a0bda380c4a112751be633e8681182d019e76e8edf1482019a03cc07909691ba630980228dcf177c78b8df915ee2bfa030cb3307c614442a280608dc3128c268406195760184599822707aa01445d686dd894a10ba369cedd1dbe290457889cb0da51b6e18f8bf28daf1bb404946418cfe128c32042c99bfa0b2236acabb07ca053418f83b28da7128c25f46cb95aa172c2958d748d87062432346bb92021c5c1da46b5950a129a20ecf0b08391ac666089ba84172fbc1ae820a84bb28e442e83e88417082c282825c8a83150455c46af864a347c69441c1838208c2354c92317ed1a966258aad18be2c3c3b7435986b2288a211c7ff08451a8e0f5866d054e1afc4de4677910a26f22f7c1330bde19da34ece4f10ce1702123ca5f124628dc41984ca80bb38ec727805d1dba3b7c52089b115b208e412346939cae3754751817a87132acc2a284150712135a1accb871451083e146820e8177395c31581f9179e2fbc66d884101760d6233cc5a104fe19e212ecbef06ba368412e45d38ba618a20a4c3d902911a4672b82368d1f312c3a6879f1a3e2802336ccad1c7637c412b866c848f339c2748d9d1c8626f472b8bef06ba091a343c7650bbe1b3a2eec5dd1522181233acab30a6614c44c640d994720362337cab3162226da1e8c0d107a119b6702805c87a31a7c1e846698c2e18fa0dfc1bf034a145a333cba90451196e35387570a5e121c4e046578186034422f46559562140c38086f28ca716041144443885a110c63b464f94d617d43bb874089a71f2c2f58a5f1d410f462fa878309a50bb60fc8bee83c32b1c1e882ed03c2323a0fdc42d03f518de299852f136d116e275845a8a0b141475d46318fa6354a0fccdb303f118ae72781ea8c4f0f9c68344858672121230fc5b70bb63932212c90b06162692202c425080a145a30dcc4b18be164c67f46198a5e1d6c6ba43fb87f60c52183c36905d60b8a16ec90910960b72172c30705c9136e4228a63112101762e2805d09b517ce6ba82308bdb2a1418584c8863339e4364886710062f3c41e83188bcf168433f8f06863b027c005431983920c7472783188bcb2ccc26c4149829208a22f0cd9d0b89176e059830b09910b9617282e28bb309ac60c45d194e21726280848e8b8b12ac2e0c1eb054e13044f689bc8b7b0c1416d45af85360a6468a45ab85362d5a2cec107068d05263e481488b2f33dc06e4119816604622b3cce50acd160e62585828a6b312c5568c5f0a69164e625879c8b072ab462f8b0f1a6515f6036899e8af737f46b78cad08c635c44dd8021164115de03682308ae3241c4f0456799a61bb45b245658a7a2a1448e455d8922390a22fcaad04623bbc28085330bca117a2accb3317e5155e4f18a928a9316c442987228a8b0554610420b9d82082c28f81c9067a2bec0d345438972188c63245419246071a29cc52f0ef614042cf859c8a6b2c3c1a245158dda1b32123cbc9048e368475d850504b912be3bb875b0fde2cf428a43939d86082a14fce63053e0df2123cec10416147c05d8246846f2fbc1ae8bc91b4212bc420839303923aec19e823701773b942bf80ba86fb1c5444288b9183d08fe55c8ecf03d61f445f7835d1d3a12bc6d08edd1dbe290411f839d06f9149e6f483448a4318ac556451f841221042bf8ece861f2ea4187450587262f2a08bcaad022e3bfa27cc67b1c6619ca271cbe31ccd136e0f58e3b09820a9c72189bd1b3a006444244c395721f2c52f83390e2e0d543ef85848983393c0f58e5703f20a9a25ac74d1c1112be5f7835d043236840e48ee5046e0cf2253c8510f290966380812f04b111a653184688907298c644447186062cc2234c833145111961b8890c81bf0c2406f42c99b9e) (ReplayFast.packedGroup 6 0x1d9451c84f70d9d082e2ef876507aa243c459838880af063c2ef8a3918961d3466983250f3e1d9400d8dfd1ac63b3c55c8ab10c8a015c34f86071ade0be477686af1bd22a8c6568df1059238140f48e7900ba1afc17d86ff19ce367425588030416006c6fe8d631896045c0c78cd30eca2ac434f85df1472181c3578aa31bd237c47028ecf156602cc3a683250f3e19146b78eed00ae0be416481e91cf2017417d86ff19ce36742418833195a298c75d87df0d3a31fc4cf8edf14e2128c49a8634841738e4721868d1c9e1a4202ecdfd1be238146568ebb1c76118c727862b0cda299c02e41e997520e520c7cab315d22ae2085cdfd0d12042c2934117822e1afc6b18c4b0e9a317c5568b0f00f21e7c68f8a011ade006c02782f9157202841098357152a2acc5748cd3161a063c1648aaf1bd237c46fe8cad19ca1bb431784910956200c69b8abb1dda2fec3b28ecf0e1e236c10583c9063e124c0f4420b8142045c00d8ab904260d5c5568aaf17f61c3c46d8e790d7e358c625874d18be2c3c03c879f1a3e28046b7804f05f22a545598ae919a62c340c782c91bd237f467286ed1a6e1e947768ecf1d76393c0d5411795762ad4557801b01422acc55c81171d760c4418f8468822f358c625874d18be2ab458780790f3e347c5008d6f003638ec1ff8a9519ca164c0c78463156a37f43768ab915662ba4669862f0922390c0fc8aaf1bd2013c17c84c70c5634dc28a84b91dda1d9448480a11d9e0d2c1058e79118a237c08b83450da6398c73282cb04ea0b1c455887b1c9e12643494345955a2c3c62f8c4b0c5e231408b86d304ea37543e9834509c23612249caad161e317c6258ae91d62334c591862f068a15340dc446982aa2fca105c1f90c563b3c1058ab887ff084c1ab8ab8871313fc2174357955e2acc36a8a390bbe2aec0a683e507662f0c3b28ae91bf619bc659890f03123b145d084a3085d0c4655d831f0792086c2ef8765155a12e44848ae905d62d9c4f58bf31d622f8c77880250c523aac1b48c991ddd082e260820b00ce18c2178c7650c81084e54a8ab080c32ad427b82d11ab60ea200dc2f115622acc55c8abb02260f8c574801b03e234245578a390bbe1d940308bf917f613dc63381890dce171c1c483350c2e2ccc314808117b6320c0a5889b0f620c4430f406195762acc55c801b156a2abc2ef85db07c6151451c8d0900c105ee3b285df0c52221438a827d183e2c4c4e9849280372ab45878c4b15662ae455d8ae919a60c9462f8b0d1ac60bc43a68c0f1ade282c1f181131d763bb469b8ab11d9e05ec73c801b0d7e20cc51b83ff1c72307437686d70fe6131c5578d1f17f22fec24381890dce37a43378df104ae339440186890426390c0f48357068a3b7476f839b18f90ffe5598abb07c61514089839902822ccc1138cb304662abc5fd85df090e2bfa00dc17b1cf2312c5598ab915762ba46698325161a358c178874d181e35bc50583e30a8a044c75d8eed1a6e2ac47678ab51c760bac1cc814116662f7c09382e71c1a1b5c1e183cf01da1fcc2638d1f0d4a37a46678df104ae20d400d42b5946e14c442284f7056a1d9424387590aea1eb442e8229074e310c2e7417b8142231455c8aad0a6205ec59b8a3711b6160447f884502262abc5fc84f70bbe1d945088a07188615d42e3844102da2c0a0bdcd6305e2312c3a680a115662ae455d8ae919a60c946078d6f14162ab45878c5f161a2ac436b87f30dda14c446283e30a8a044c75d8eed1a6e3b3c55a8e3b0282131c7278bdf155e347c2ef87651bd224546f882570da605ec55d8ab31bf613f41ea86dd17d905ee67286890426390c0fc8e57084605ec7318e65068a22ac1638c7c85cf0b9c2de4399816e369a178cb4105e1006e3158e4f1c76084c3458e430b8201740fc8e571482006c2748236872b298c34f8bbf04b90d8e34f8e7c85e32abc55a82eb14c62acc55c869f14720bc405985b717aa0fa4146829115760ce418c42f194721a7c55a8a6315662ae4556848715762ba41f181410a8a177c5ef8709144e0ce4178885c86332ccc70342f181d638c457b42a589660a92050caaf0141093651d869f08d102ee1268762814302ec27b88330d7e358c5598ecf1572312c3a6823f156234dc3298e790cf2334c3b283250d86303c5058d6f014237f417c8abb1dda1c2c67286ed0d7237a404982c91be20bc405981cf02a2055c1b58e4f1c721ffc12b89bd046e395c7218d1f04550bc633c8ab9017602843858de9106608fc6698c4b19ca1ae41928d630dda024c6f8874d181e35bc50582f9059237f46568eed0ca634dc35f8ecf155a317c6c88b0f0d12207c255880303d2361400f848118fa347c29341e99cf2391434682371c9e395a0d5cdf1195a358c40f84ab100626f4351823700ce33a2050cd63017620cc11f8c4b0e9a19e46698325181e35bc50584f715622acc3b286c30ca639e451d86bf1d9e2ae405080b306163bb4089870b09923aec67281511afe393c3768e391bd21ae430b889f0126095c3ed8b23137a131c57887ff054d028633c80bb15722ab42438abb02260f8c0508339125a1b9a050c0bb0d7e1b246b18c4b0e9a20cc11f867919a60c945058c0f1ade2ab46f487db15622c3469b8b0f18be028469f825b1be220d46f08ab91566121c38586ed19ca)) (q (ReplayFast.packedGroup 6 0x2aec693879b15720ccc64042139d92177c3098ba911aa173402b885d0efa211447d81590426238436f8eb50b9e165411885fb0cc2197c3df81b108ad084e30988ed11ca2b240f4c47d139e38fa05fc005008607a41158abb157202fc1f18333042637e4557869f0eca177c5df8a39085e215478b8607094612841688b3a8457001402181e904262acc3598a850c261ddc37a42138616363a0f4c0050086349c5578bbf11f6298c4228ba90bbe1d9434f8a390fde3a4c42e830f0c0e336453c8a7f0ae61f1423c8a390d3e3b6c30182310c02063e41286fc82b328c452a8a2e82a71bb43668066825719dc5f7411f844e020c08f4125956a293469140f7956a23a4417853d0aea3492021c04316822ad205fc33315a102d655a8a4d10721082021caaf00862acc55d80051562061c55a8a3b106613dc0f88cbd0e3e02cc2d586171a92327c1c88b8106da29c402ec4f70c8e1eb46cc8c4280872ad455786a717f101065188a55145900160028aae8037393c05a40058036001455a86a717f1009655a84f70eae38fc59289d3139e129438380ba800b2aec095812500362ae41758af5051a0a440a28613000a00941e4821b128e24fc7744025800a312c3a68ab90036049409582eb15ea0a3414881450fc21e7c3538757017e063c6308cd30c26056467286b902a61adc0058d611ade0d44376884f1c9e39e47768ecf1d763b24495892d1bd212bc59e87db1a6e024c6f888351b8e00941758af5051a0a440a285df14720ce47018af710ba13ac36740259bfa381401289351dbe17146ce849101ee1a22012c5df05a22bdc42e84e515e2339c2f0400595762ae4095805d07920c7c39183db04360bac0928af5051a0a440a28be317e6215400d8613109e1d5c3538a3910ee3af42ef8b2514f62a0452a8e77007e070c23e80250082208c11e804305160a24367800509e229c202ec01b024a04ac1758af50d4e213c75e8a6317f202fc6b08c4b0e9a2ae400d812502560bac57a828d052205143f0879f0d4e1d5c0c78c6119a6184c0ac8ce50d72054c35b8d6f0dda024c6f48df1106a002c1a887db1b8e34dc69f8ab10bbe3b2451c8ebb1c76095c02e8edd1dbe272c5d0405d8c562ae400d812502560bac57a828d052205146f48c4b0e9a1f843cf86a70eae02fc0c78c6119a6184c0ac8ce50d72054c35b8e4f1ac239e47768ecf00ba0a9c0bd89bc82b32aec6fa8127074a383a0a2cabb07a6051409340bf817e2ad400d86a717f102fe00d81590e7a2aec0958ab901e61d5c17b8399051a2ccc0938b35094228e40f480bf10b907a655d812b15722ba41cc801b01e60bdc1468b33024e0f2451c86a7041505660ac8abb02562ae4574801b01e61a9c17b870907320a3443c8b331d66184c2ef8af70809056655a801b147613dc3ab86a70bbe1b3a095c01b0d4e2a1435a8ba90715049600d87570d4e2ae4556852f0ef62aec0ac812b10aa0c7c1e48909097204f448985a5031e2fcc31089eb01e636f40aa815705aa22fc0928a7b06d610ac3df81b1156a20cc44a412b98962ab45878c5f00f21d3454a8c0f0f3e002c69b8d1f1a5234fc0ac8d33065e0d44672801b1dda14bc3bd8b2f0eae1a9c7678ab91d7604ac73c818f15d2334c3098eb50be20c5c6f48af1156a38ec3f98257098e18ac72782a70d4626f40bd8dfc82b3006c5568abb0ef614bc3538ab903d222841f281590766325419c8dfb1472082a0f4cabb07ca2e320c7c52f0ef63252095c01b0d4e2a1435a865a822f212c49584ca8037006c55740fd94221ab43558c430f5a175a050c98b0ba5015e27586ce8037006c6fe818f19a6312c55c8ab300ae028436a8ce50d721bb41928d6303d2024c0958abb0792045c093815502ae084c35f874d0f3e1abc35b8d6f00160d4417c82c91c72118c4018d371dda3b3c11580fd1cf2393c4de82371cae390c68f82c2845713dc3b28650842702cc1b580fd042507a655d805707922ae418f8eb113d62acc36a812b147613dc41981170166298c036822b15662aec55c80570792049c0ab8155022e02cc0f4836a8457083c1d48d731a79083e34f86ff148904ae02b8ab3022e02cc0c787650036028455c8ab505d6086c55d83c9063e2f8c09389eb1d62055c0aa836b118a236c46f812b064106ae55980b3039e055c1b5405d9ade38ec6fe866d1376008466084e90af60aea02bc11718961d340c78cd3064a1e7c005801b1bfa02846b18ecf15723aec6f4847315763bb434786af1ade0be402e81890d3e359469b8ce51a7e1ae412d82c900ae1afc07e8e791c9e06ac68f856680af063c6f480571ac6334c62580a1022e2aec02e81891aca339435c86af0d3e34dc69f825b1be20c943478d6f00361d343cf800b08e60be41648765156602cc0f88aa71646302c0ab86ab0d5a281c50a8a11039e3bb475d8dfd1d9e2ad471d82eb0fbe23f41228d1f1c9e2ea41158c430bae390c3e2821d13b60df410740fd91b62ea468e8c4280bb2fe46b18c4b0e9a063c66983250f3e002c6f4847300361bb4050805715761a3c6b782f90d5e3bb42ef8a391d761d946fe8ecf15722ad471d82eb098e347c2cd83571826393c2758ce50d7203f402e8df108c639e446d8ba903d2217412e8d370456390c10581270c2e2c8c57884231cca0df438a887f043a173c61a42138bbe) (ReplayFast.packedGroup 6 0x358a1ffc3ff157510163f487e718850c060e4829506010ffe3758bf287e32ea41ca43ef89e21e4a1e8cc811d622c8a1d2c4630d6215ea1c4c4a307110e5655d800500063aa21c8cabb000a000c62142258a620bec3b288e9116e001411284851899078655981871a2e07ec0f043898b4215e2164c9bd03f21afc164437d846e07e472b835a86eb001430c85391b490db6403880b0fea32f41878aad08be29c437042f58ade2a5a11dc0050f9608ec6158cfc821b12c42ba82f51a7a242c638880f049e0434273436593b63bea1b0c8fb18e50d5e29d8700854b0a9455643538b42037c128434f85d62f8a1a2c00514be0bec6b3859f000a13dc17d83a70a320a2a1a1c00514be20cc17d8a3e858f1bb408542bb98262e84087860a85171d94243852b15e608a2122c28904ae1bb404940db955a167c2e4401b815a036a005c20f000a297c419876509ee3c74279800b1ace14cc29584a30f92006c21e422591d20664319893a80c337f42ae40438c462ce4169401b85ea1a6a005c4f3057500262f589a6800b2abc002800b00861ba45564005955e0024002800b00862ab45b080f30cd5002e55c800515760ccc5598c81058e2ac4004804318be312c69b8aad161e334c4be8ce5062e2abc0988de90dda358c34480ad0e9a01e43cf8b311ade011412c8a0b0fb61d942ef8487051e2f6421885bf1d76347c7678909001614c45d4806110ba091471d82b507b60f8415b80db07c6393c0fc8dfd0216395c3e8834b0bfa336c420822505961e1c43d8bb701da0a5400d814f85161c0c19e8ee1029d0ad63918f171bf21472122caaf0eca0ad2005c043155a242455c800515760ccc5598c81058e2ac40048c5f189634dc5878cd312fa339418b8aaf026237a43768d630d1202b43a680790f3e2cc46b7804504b2282c3ed87650bbe121c1478bd90b7e3aec68f8ecf1cf219ac1cc853300c2393c0f58bcf0016010c55684b9155e1d940028abb0bbe2ae419984f7106617c45fd82fb0b8e283c50f82b30b9631941f383d51d622dca005ce3b00160f8c0a08d148017358c3448dfd021609140fc8bef19b6395c42082250c620b2c3818bb7052e3b840054321803e120474b42b58be22864557876510662fec6338b4c844b358c3e8822f0e060a5c145833d029e3b841128a41176e339c6be835280c32abc2788a9f0b8d002e145814f067900265578043155a148c55a8043155a002429888e90e020ad2004cc4b0e9a010c5568b0f18be01e43cf82c71662002c1908ab51bd21fc466983431576001455c83330dda0a843ed8e391a6e25f4672834f04ae1afc0388e4f137a39e45f7835d0f4a28ec27b88331d9e3a446b18689015a036c72b8bc91b4221041a2852d0a6600243b2833307c616bc6dd8e031e2e0182004cdfd00ce3aec0048c40868b3b3c625874d00862ab45878c5f00f21e7c1638b3100160c8455a8de90fe2334c1a18abb000a2ae419986ed05421f6c71c897d19ca0d3c12b86bf00e2393c4de8bef06ba02b406d8e57179236844208833147630742ef876509ee0bec1a28ebb0792354475883e7097224246908eee868b2ab4381829705160cf40a78ee114822bc42dc85011212123a033c703052e0a2c19e814f1dc208940338cc486432abc55c8abb000a0f4c1998043155a0c845748ab886432acc3108022862702b406d8e56862307d43bd895a861f032c32b42fb8eca35d216acde904890b2671d8d96858f010c54a41bf956a226c0df881c8587263c11885e90df50aee3b2820f0be50ade72781ea85672c1437342a78c9218bc6f983128353030c1e840df894606a2009c3f103e6037a006c00d00250a5e7738e14835f3b940d742959dca38520e4ceed03910a2e776836083d71ff40f54289898e07aa13acde10ffd09663db88ea848b1edc72242379b3a3912115c3390769082e1058aae84271774557420d89a62ae20edc6990c9d05260a48ab8836b179455d41998a7a19d209dc489157504e630d8582825b0f8c313411f84b22aba05fc545157502be1f78aae80f70a3c60440178022005a00ac015027501966b7804f05f1015e30081988087001455c8043017e2ac42268abb0666349c02b829507c62d6403285c31e2e02bc0f88d15052e02ac03d8c7703b60e441b28aaf056e0acc1068b34815f00140218d270f362aba02bc00500862aec6938ab9066602fc558844d155e28e43cd82130bbe1d9442288fb025a286450480570b3604e455881f10c2e262c4d180010a3602bc055811e827309a46938ba90bbe1e6c5ac82450e3d04b600280431576349c05f8ab116b22abc3cd822b175223ec42287650bbe07c451c8ab9089a04b43f38c4300ae217474986df1316173c2ca86290bf60dd436784f10462224c0da8c7916aa049c11b8586825b02fc558800500862aec6938b59155e1e6c109822b17521d942ef8a3915720ccc14782eb026202cc38f86170c5204b447d884514721aac50786ad143e310c2b980010f8a146c59989db01061994118813917b504b602b859b025a2174134820b1a0a1c8c59983e704220c82122c1f102ae05541b381db1666000443789c70f9a17ec445423798de2cca115c00500862aec6938aaf0f362ae41998c80842702fc55880050086349c557879b03e228e45ac8ab9089a14f454287570d4e084c55780050086))) (q (q (ReplayFast.packedGroup 6 0x1f2c44b8bfb155e28ec3b2802515760e6417584f708d62a2c5a085df1246062455885c719861b2c4e980ab13a600143e58abb0286320461186250c5a24041dd809510fa105429982fa815702ac30b8b330422138a055c9d3000a248c52f88330f96225c4848bfb155e28ec3b28abb09ee009475989010e56049c1dd816310fa16e417a828b10be1462023caad004a2aec1cc82eb0cd60a3c023853301720b842c7890b01562abc17d8abb0bbe1d9427b800514be28ec4198b7b0686171c5028a1f02ba05940b68eaf121e30cc1a78669077d02ae00287cb004a0bac14782e1121619ac55785330bbe1d9427b883316f60e44380885f17e9017672786c9000a39e435f8ebb0afe2f3c5748ecd035e2fbc4de83231bd202b2023c025037619aa01ac0ab157500965578047004a2ad455d80b301ee053430b80af156200144f1804703e22ad40128aaf147620cc01a80b30eca1f2c52f84f715162d044918c1d0bbe1b0c02e8aa70b8e18a469e8b2d1216071c622888a815f00144f18aaf0eca1f2c55a88331476297c27b869f00da02bc6b4816081ef00144918c0b01fd033e00280b59e1620cc51d8f0101fa1aa201ac00514be2aec51a822a804b2ad40128ab1168100965578abb004a05340238ab509ee1c7c7484025956a20cc55a80b5019e011c0598abb006a2ad447888ef1a920a6c14c8b330e3e184c5578765156a13dc0028a4d183a177c3238ec90b8e1c9439b8ddf0ae21c4423e8024819f00d402e40b595622d02057c88b18a602bc37282d281470c9c5f9405d808e07c40598aaf0eca2ad427b8a4d183a191c2c48b8114e22a9c02e40359576050c0238aaf156a13dc0598c8115d21eec19c833f068229346838035005a33ec1588b091abe03dc341403595761eec19c8d07156a2abc52680470166050c27b8dc31562061c2d18b09019e03dc01a8831106e0e3459e8d49199a08ea01ac0050f962ad45268abb07a613dc05182ff1a9234f4789890b006a02ec5f5824e814700143e58ab5149a13dc0928d25167a0432023caaf155a011c05180b481f32aec1f68aaf1476053427b800512460f7c6598cc31c7a2fec60a85b90f5a0a2a05acab5106628ec0028a5f1576053427b87cb112e248c07f8ddb09961d940c48ab10c6e26dc1c480b9016e02d457c887d1d660eec65940b586362aea051cab510662aec0238005155e2ab434b81470c6e242406d89e30f962a540f78ab509ee293460e87650bbe0e242e3887d0462052c2f58123078205c44974047956a2abc02380610169011e71c8aaf1bd2312c3a68d1f013e2ab45878c5f00f2280455a80f9168233942c986ed0542334c32482570d7e34dc00284f70eca191c0518baf1956001c00d868d063a1fc43ed8071008e39e45f7835d02163b3414b8bc91c9e395a085ce79156a00142bf86bf02263aec10481c9067a069c14a82071792393c72b40a3956a2abc05180610169028e55680f9008e2aec5578765156a29340028a5f090e248c5fd810b018a032c09689af0cf617ac6a882b31722243c1998bb101460172085cab5149a20cc60e8abb0bbe1d9427b80050b720d1414585330a3204943d683a705fe05dc79083d081f32abc02380f9156a2abc5268005155a1a5c0c38945044a011c55d8c4d1846050c0dd810a81f300143dd8c4d06722ba46838aad156a2a2c52f8ccb03121a5c07c845082172aec137827305ae2a6478940f986da1fd41ba4047800a2ab407c8de91bfa347c6258b0f18be01e454a8d3713121d3404f8a0119ca04e4197831d0fe21f6c5578697156a1afc27b8e39008e334c3b286ed0c8e0c5c655846314960b1c08580710fa61a346ea835d155e2ad427b8765000a191c35f8e390816286473c8bc904320e4c3ea8e4f0fa1011e00289e3155a22d45748c810672341c7668ab5155e29342bf8de91bfa347c6258b0f18be01e454a8d3713121d3404f8a0119ca04e4197831d0fe21f6c3e589090b261a5c35f84f71c72297c243883302fe0d540838e85112e118c5258cd90462339c0388e7918e2365c3468bef06ba011c0028aad15d2041c25c89091576061c00181bb062217e2023c1af1d760d244a9804715bd03e655a8aad155e03e427b87650c8e2ad43b58a4d000a2ebc3b289e30f96242455d8a5f090e20cc00183910f4222540df898b0df2366207ccaaf000a2ab434b8ab5175e061c52684b91212278c3e5880f116a387452f883318d60c3c0df839101f206ec18885f688e7333c18940b5956a13dc05a8c4088d30d2c0d7ccdb041206ba22ec531155e23a403082fb166e2abc27b8005124621f42208c4080732aec1e9858b007208740234451906600142c08ca5188510866258c5f000d102e5578061084109fe5d48aaf000a12f420584b913c61d942ef83010fce1f1c3d782eb195e09fc12a825313a61b721abc207043101864748356803f01846cb801f090211420d7c295035e117210cc2190afd0b1e6f482c685ab2fc4217410b9a6e2ac4003810b05a9117e1178296874b35bc1d2442397920a5a19dc88315750ca652d849c86032abc00284bd175213ec620421984320c02115cabb07a6050c419822b144d02ae0a1802d189a0cec19480ab0aa5108655784f7000a21cc62042979b4221040e4833d034e0a5414b85050e0505fe68f80791a6e2624557817f1d22) (ReplayFast.packedGroup 6 0x297c0128abb01661c242358a270356302a030cd1f189612d44c4874d013e28046728dfd001638ec5578b470b06164c6b1832f0f4637a40328cad08c6292c15b8bcf035e2fbc00f81f8801300245588005000e248c5578a3914be2aec1b88373066a0cdc02e88451e161aa47538c430fce018445a8aac80c32ac40f88cf70cb10176002800712462abc51c87cb14be009455d8ae917be0e6438487df16661d942ef8a2713b60dbc6058bb9155a128c08785e680130024023800915622abc6408765157600144918a5f004a278c6838e8500ba185c0ab815516460dac1b488fd046214cc61580da80bb2abc2ef8765157600144918a39076a3acc1058177085e062435384a102a2310c556817d1169011e0038005155e28e43548f0b18861f9c491884514be1f2c4f18d071a190026002800712462ac40238845155e28e43548f0b18861f9c3dc8a5f1d4e23ec3e589e3116a04045568cf717b6320c3b285df0b8e13c443e80090461011e0028923155e28e40128abb19020e643b285df00860f541058177085e062435384a1188600040be8b33116a0544556404395760e6400281270e46055c0aa8b3306f60da4437402d8d5a21345134007804a2abc55d8005000e0f241938a5f005a010c6978c4d136a3ac4023869f177e2abc2ef87650c5200142fa80a70292128431f805d0f86263c1f78a7080bb00143bf878f13fe335c5d04043805a2abc0218bbf07e1010e01680251a4e2a52016c007005a2aec193849a805b2aec0128ab10086349c003805d07920c9c2af815702aa061c1b38587136a00b455785df0eca3ac431480051a5e297c49180ae80bb00940218d2700c1010e0128aaf157600b42ef8765000e0c9c0028a5f07922ab402e8d2f1d6218a402180470a6223fc06d82310f86335c4da878b124501765568025000e2aec193800514be0f2455787cb13c612e4758862300ba02c41f8405d955a242400289e30f9612e4407821b15760f2433582eb0a663bc406d8c9a808f2aec193821b07920bac1478cdd0e4500b603e8007800e2aec06783331b8500560618a710e75001e0558025023200b400a8cd31a6e011c0128aaf1576177c55880cf06663b3405580c7029a185c672817b1bd22ab429888ff01b61bb40028025155e0bac72780071ac61042003c0050afe347c625832513121d3404f8a010d4a0cbc18e83510fb6002c71d8aad161e317c18b825700e23aec4de834b107a009455780070036395c02e8080818f2abc05580cf06722aec19985df005a011c556853111fe036c002887d1576297c51c8bb90f1625845a581a5025a08c2040c00514722ee475788b880bb002c71d8d1f155e06e444285351baa1f4466d822f052a053a016c015008e2ab42988aaf0bbe1d9406783390156031406384a3097e23b44728aad0b42128c3b28abb000a19fc06f842f165e264412889cf0f121dd420940159562061c55d80cf06820cfc0558047004a2abc0a18c23033203e45e8805d005a163c1b38081002a09a40128ab103e22aec137826704e63b2c07480dd0b4e139a07cc0ab1562061c55d8c23019e0ce409680470332001455688ff01b603e40238aad1562061c0cc8b2f03760c4207cc87d04621f0c5c940f7935e178a067c02501560464023802501562ab4626827e803f37f412d8a4b003d02de3ed86ed054102be47d80050f962abc3e0878d135e04d411884f11472171a055c04700c32aec00280030601011e0128aaf000a349c5568697004a2aec335853305d60a3c170890b1a4e011c05c80b7155e03cc5f0830d0b1e018406d800514be28e42ef876512460ad413583e3025a04a45998ccb1d660b52030c28f15760f4c0a1893d03c1011e02380250cd62abc1478a390bbe0bac170890b0a66349c55d800500062ab424389230f961d9406d89e309720e544c5880f1b3217fc5384047804a2aec33580b9016e163c640400b955e011c067800a808f00940238119155e13dc3b28647001601841c8405d8ed21d5c3f24047801623a4557802515762ab4298893b08ba129473b40398aaa0012005c025155e2aec1cc800b1a4e03da005c02515760e641758aaf09ee0014556876514be20cc2438bfb00160f2410d8be3087a217c28c851704521f3411986eb01fa0ffa005cd1f1896317c5568b0f00f22abc55d804717f60094055800b1a6e262472786c9106628ec3a6809f14020c746f487f10eca0e6473c86bf000a3aec2bf846b0bbe248c6b18cc31ade1f6c07c8ce50b061bb43d1804504ea2f3c01c861702862ccc3148cd302822e940038ecd054e14d412c80ae80733aec73c80ab1c9e1afc5578aad1bd2312c3a68d1f013e317c587807914020c743f88047106600142358d631ade1f6c3648abb17f6002c69b898901f2160c3d1804504ea2f3c3768ce50afe2ac40858aaf008e2fec55680250156002c69b8d1f01f2160c6f48c4b0e9a027c62f8b0f00f2280418e87f1106600142358d631ade1f6c4c48ab11c9e1b2451d86bf09ee00e408a89bb008a09d4667805c8217334c00380ad04b226f45f78357035e2f247668e570026049c09d823707860f3c17380ed0a6903de00b80b3166603da07ec129166502be1be81ae815720cc5578765155a009455d82eb09ee00143e5890901560f2410d8be3087a217c5fa40ab800a011c52f8833155a)) (q (ReplayFast.packedGroup 6 0x6745568175159d002634f81f503e22ab40fb8c6d0a1623fc56089710011009e2fa819f004e077a02ecaeb19ca334c3768da91b25013e6d4819480172aec015814d0152216c0058ab517f101265f78047979e06ba019c1cb00c1009e78583d880172aec0a680e50056358c0058c5f1e5e011c55c8ecf07ca009c73c82ef0152216c51c805d156234dc0908c25099e10ec6698d1f0ed2293c50e80d3013e013c6098a01131226745a484d9125e32cc6b782931c9e012475d8339182a289c664821d10da114c3828e3b19ce37a401980a5074a1f6c1298dfd051201ac5e781b71376292c01a8d9705922edc72b8bef0596108a02ec02701522aec0238ab907ca03944ce892f05260172013c00b155a2aec0a680e5005602a442d8027184a299455881f5108a23fc531850b00ca237c21a402781ca00ac0548abb029a216c0238ab907ca002c556809707660e0c08e8cb3066a332476280791472177c0138abb029a039408e802b0152216c51c8a6307d1009e55884cf1cea1da400780a518261c140b480270cba0aea032c845047d011e0058aad15760534072802b00ca01ec032804680f702a421d885b133a30e45a48293121608cc52f84770a0e0f645138a3880f3234c46d887680cb002c34b8aac80bb0ce401c404781ca28e44228abb00ba2db4780400b81362aec0a6802b001634ac023818301322d22023cab101ca298c04d8709023a0d8a005c00b01ca019400580e5008e211452f8abb16da047473e40658d7a248a02eca390d51011e00580e515620362021c3f3182500e65318362806b32b42318a4b0512010c5e78019091604ac0d7400b95762ae41f2809b029a00ac04c800b07660cd427e402597520e2a005cabb01ca05345588a63108a2f0c1b1400994c61b8c72c4007801600140038aaf01b2002c00480250bb62a52005c00512460024003805d155e001435e800b0226211452f80350f9623ec4f1835503be057c2c24035806a01745428ab1155a07c4012800b04362aec1e48009155e02cc18588df008e073c18385bb00a2038201acaaf000a017424380351e160f6201ac0350012009455d803902ae055448f4035955e01742438005006a3c2c1ec4035801200d40038aaf00ba14c447f80db090e001425e87650016044c012821b15760f2452f86bd06a600e430b800511b60d3c2c08eab0382066a030cdd508d100e60058abb0012001c0028aaf00ba143435e8a7914fe14c40898845004a086c1e48a5f008e32dc01c404785d6231466a8178806b00245588007000a2abc02e800b12461af45428035155a23fc29880db15761eec61181430226009410d83c914be28e46838ea7199616e411880610ed22c240eb8533008d0186133825080bb2aec00583c9001200941cc805d02ae055459986eb06d204a42ec872280bb2aec1758bf309b20cec1958bdf0992097c0e1404783ea2cba005c02500122ac40058005155e176c20889231472297c7538abb01660c2c0a881cf02ae0c1a021c2b7008d002e5568aaf000e001452f8923147200b400480250016211478586a90d56310c66c87af00c9002e5568909155e2aec004800b07da24a46fd805d000a1f2c4f184bd00c1002e0128aad121200143e58aaf14be248c5588abb13c612e4005805d020e3a1468380610086185c0a1815702aa0dac3b2853316463bba021c005000e248c52f87cb0f1626a44f18d07155a3a142dc8b471d422abc012800914720bac25c89090e5609bc13382e105b60a4c146807b0a6602e45138895038e03c44fa8255162a07d43c487750c86075c10e84a509a21da42bc817904021b04110882a801700940038009000a297c4918aad18961d3468f809f18be2c3c03c8a01063a34dc4c48583065e0d444f18ce51c9e39e42bf8ebb001638ec6268cd3062e37a412b87f305122f3c0218ecd1d0a341c0d78b4717de358c0fc84210035019617580050f96278c6588db504fd01860028a5f15760f4c1ea87650bbe10bc25184a10892150202ec009004a2aec0a0833700b9010e55d839902820c62004c06100862aec0048007004a2abc00285f513c60cb40328bbf1e160f647528a3880cb2aec00b83990ab1018654a8042808f2f3c6cb82ed035d010e00289e3000e010c422800914be2abc55d804706721c5c03086bc808f011c059802505d600144f1800700863c2c422800904362aec1e487cb14be2abc6408bf31d62055c0aa876517c60c1c7558061084a2da4460845a80c323ec00287cb11b62692021c047008600940048abb079200143e58a5f002e0bac05983990e121f7c599889513b62fcc26c89010d760eec26181e7193612c4407404780862ab45578487008e00140838cd91169011e02180250012001449182eb15762ab4484821b079200143e589e303be12e42f5880f1de2070c41482311dde140429983cd05ed010e0028923155e002455d831f004a0f24021804715622ab40f88845000a33dc3918ab1000a297c0d18a391d4d011e002836115760f2424388b51d620f642008cd8801300140038a5f004a2abc491800906c6324c38440098012011c0048d371562001c5578a391d7639e40328061155a00144918a5f1576278c0838d0703be22d425c8e850cc6166431b80f51b6101867668005124615fc52f89e31a0e3a140304065800a001c4918aaf1472) (ReplayFast.packedGroup 6 0x304c118860d101d04465568ac114ba29541ea88fb108a177c4ee811119b2200428381d90446115c102864d028d04461bc8aac81cb1aac3568cd915622aec0548189124201041e183cf07aa23ec03485df156a0bbc55c80e502a202740fe81cf03e2185c0ab83b1075e2ccc1b48c75025208441728dd105a21f341298ac70502111c08d8397070d039635586ad19b22ab425c80e5155a1aac3568cd9008204c41f3807912560de2072cded06f101e655d8ab51ac6002c6728ab1015201a466982830dda33b42388d6f1bfa37a46568e3b01660e9450582f918be024c52582b71b522ab425c86ab0d5a33640c483c3079e0f5447d85df14723aec1778ecf1a6e243c7628c15043a03941d884151a5a323403c8d1f085e007c01e81f904a60d2c073816913161f1423c8287021e362c0d78db31ba9039e3688a730b8d039655d8ab9017e2ad455880a900d22ab435586ad19b2062442285df1e2e135c0ab8369060e0de4045cab505de02a400087c5166601d40378ed50582020c03b808b08ae286c4588c7502d1010655d88451572010443c872307ce28e45148a5d14aa21dc49684a715622ad409380a900d2039404e8b3302521f342c6838a81cb0f9c42288790016185c47d82ef155a12e4560818100e600f40728cd9046a039c599812904221f342378111078e1d9c48b40e58bbe00f40868aad09720f9c47d8bc11192238429087bf03da183c4e8815c80e7360410880e51665010655c8ab51562057c04e8ab115721aac3568cd902622ab4020892b06f101060058aad09721aac3568cd9024e185c47d8845156a1a140208a5d00e62f046f6818118862b046a3803d1b020f2c10e89d11829057e55d812702ae2ccc600800102521c8c62187cd07ce1632039caad0d561ab466c8abb024e055c55a815506d2185c47d82ef07ce1c8c600807300ea01bc041815f007a2b2c62185d70f8a137c10e847908de0b044588aa082bf2ab435586ad19b2360410e885906f104c65588ab515722aec1e4812702620c7c0ab815f013a32ec09489eb0f9a1634000838a82bf2ac455d80a900d22ae455a813f0792049c0ab8155060e242c18f8eb10262057c00583c913d60bbc10d8aad09723bc46f68845125a0d6449f8ac114aa29740ae8e7682bf211443b415d8bbe2ab401e8dd109f2043431d87670292174209fc0a915760f24093815702aa0c1c485831f1d6227ac17786ab0d5a33640ae8aad013a32ec0008129027e310a0aec6ab0d5a336425c8ded18862b045b3803d1a8d053e1fe87550bbe1b1a0a6c7550bbe2ffc49f8dd0829729c46b6853f03ea17ea0a4c5a9059d051e1f9863c81f70ac4005858f16663acc1c08d2d14de10bc5dc81f501f610fa058c21d00020cfc637822d01620d944c582290cfe04ee6f1819082730b3457f41358d3e298c32a8aad0f0623fc5558460809332b45258048825723fc52f88451246177c25e89e31e161f2c62e8355025615044a58765021d04ae47f84b913c61f2c66c8818824b2ab434f8a6311fe09742a382a48247128c4c84121998235f45be81b6823f2ab41bb85c915e10126727832305920adc02440359496373c15b80351dba3b7c520839b073a272c2748c7d015904765d484f71881041e3b485df0d8e041a08cc9231306243a083cc1514722b544368c431439013655c87cb06c2297c08388fb108a1ab4621841d18ba336402685eb06c90456538856b0eca2c92089ca6311f621143df80f908523362088c5df085e2c9459a8719160104364e786810c7503a655684b90bbe304c51c849501d21f9c3f4810d0c22262c5608110821b2ab425c88fb02262aec1998bf30219044e2ce8ab881d32ab455d88b515720ccc07441118a0e1642086cabb0666049c759847b123618f4631880e82170f542ef8a3912561f143dc890f08f2043c5d041018ada2c4a074caad097228e447d8abb09ae11ec4648a8901d2084c3df81111e1d03f6281811f16e103e63df8b9a81eb128456540e98bbe240c25c84271316148464885471886304a072c2350ccd038655d83e3017e177c51d86170c22031c78b86ad09de0cd450e85ac812f1e0c07b809681bf0ce449185c315710376189803281b729c4118815f05bd034e5aa8441043a08a41798cd51595033e565822881931a841144059902220340b587cd049601641bf8b8f15420ebc67a8b54818f185c30a8e4a806f2ad451d8bb7136213d444f8e61006e09f417e81bc814312f40018f0b0451014655a883b1476156c3b28ba911d213dc207820f032e0ea40508228801f014400740c58bbe1d543098ab5149a31347018e3f020a0cc453840b99b862ac204dc8fb1a81024e69b8ce519a601746d4825a80432ad4526800b19a60a0c7048ab10dda339404989bb1b52352c6a6802118be1c4c04d81f109ee30743b2868704622a9c59140b39a6e347c4c440679082019a057c7550d4e211453188d10a9e3a4a040c3eb010102b65e789bd17de0a5c3768bc90d9a11ca03ecab10bd2255c03e878318a102ae33f87d7095219c2052c0d5019603143c182c2803702b400d82b70149029e3c18a8c814b0bb4023409f86460c8412c40998d3e28ec15740978e6a08c2040c19303a101f637f89ef0ded01ee6d48c5f0136154c267805101921d1203cc787050a286a035cd970642006a030c1f10342)))) (q (q (q (ReplayFast.packedGroup 6 0xbc55c83e3017e2ad455880130066003c48f4033956200bc01988db108a101402b4033956a38ec0178c5f00b22ac403b88df157602a40348ab910aa177c1f18043155a12e455d8ab9156a05041f180bf015201a40ab8b3306d20c1c4fa823500de098c49080830066164402083b103ea165458a8c750c8601ca021c4cf16960ecc3b4810506720b440218ec5182608c203bcab1005e211402180568027004c55d80a9030e0a3c4da8921088637bc5614073807a2c9202cc00b1ac62ac455d80a900d2024c6728cd305061bb467684711ade37a412b8e4f14161fcc6d48245157221542ef8ebb07c6004c1778ecf1a6e185c07584cf1696049c3b481e303ba30540e9842f1a3e087401e86cd1632094c13b81b704f2333c3a380dc80af2aec55c8a39156a050405488790a2200cc0ab89f51241010e55684b9156a2aec47f80a9157221542ef8a3907c602fc0c486ab0d5a248401983390082133c5a58c8d1a5a079476280e714e1010619c80a902ae0ec4183826308de2c5410e803d1596175a019cab515722aec0a083e3017e004c0548e070b86055c59983cf07860da41838075060a09b45638385011a022415e402f95622aec02b8ab5013a02a40e781f1157200cc18f802f14fe236c46688d705de04fc5f9804102ae2ccc25d84b906d2085403f87cd08f22aec0e188231542209c4ed85df14aa010a02bcab9156200cc01788db119a2ab425c804195760c7c55a824301520f2410d8bf313d61c8c0ab8155101a0f6c1f08369060e1f340948b3313ea01d476a892108fe10e403b8ac6806700bc55a8ab915622aec05480690066061c147833317b224842218431008207f41728ac710a60f0c391403395622aec03c8d1f01522ad47278069005e358c6698283001633943768ced141611c46b782f91c762ae40598033157602a40f888db119a235c0348cd3001633946d48c610eca015c2438617154e262c085812680af2aec054806919a6002c6728765175236a463085df14fe29e446688c500ae027455d88db119a235c0548189140e302c0af8aef01f22ccc1ea83b103ca29c409487cd13b5015e78f8c130ca209742b5856114aa2c94755847d00ae29c2019cd1308c60a246f48ebb1bfa38ec55a8ecf157234dc00f81f91cae0d2c0198edd1dbe29040a9839d06b61f44274845e8083002c55684b9142628645048ab11572113455d8333030e177c51c88db119a237c46b80a901d201cc07c805903ea31d40204059955a12e453a80f10a4229c41de8719121e18ec08180da80832aec2ef8a391562304c53882b507ce025402c40339cae07e40208403006501e655d8ab1015201a42ef8a391572022c30b8b5f099e049c3b483d50c6a024455d8ab90116185c0938aad097200bc3568a1100f22cac0a840918ad62872045cde9156a37f46b1800b19ca2ac455d80a900d2334c14186ed19da11c46b78c5f0126373c71d846314160be452582b71b5200bc53f8a79119a237c0598d371c9e022c0488d1f003d024675d8ecf03f2395c02080331a3e100a045c11f010b1d945914073955a11ec64685208083395c1a58dfd006606bc7318e65059610cc1ad402f82622aec55a8ab9156202a40178187051e0ccc4908a87088610c402081fd05ca1522020cab515760ccc1478187150e10c422180a912422114034800b155a12e40208aad09722ad455d8333051e061c54384310886287c35586ad141e33640a88073157602a403483d5182a08747628a39121e0f0c35586ad19b22ab425c8ab5158621142ef82ef010a109c045847a810b2aec054806907aa305410e83c30d561ab466c8aad124223ec42285df1472310c5608acb007a094c0428853143631d40ea82b50a022a7c5b8812f19e101ce39183e71bda03d4621404181d201041e183d500162ab425c8ab506660a3c0c38a870862110c47d8845015201a40b0807312561f9c085842702b227a40ae4073955a01cc2438cd880e70de45564041824e1c8c1f383db07c2214c0c0823d0082024405e81611d26273c4e8842a808312e46f680a919c601cc108803d166608d466c80ce805f2aec0888ab9108a04c451c80e51452297452a8877125a21e42538041005e18541c5402f9c76358c5588abb015201a46698283001633943768ced141611c46b782f9156a393c0598de9074a0a2468f809d145221dc2538ebb1d9e34dc0a38c611b52007c72b802f15622aec0548069156a027425389dd08f62ccc09487cd02361fa41c5402f805e16341c540e9955a12e40c3861702a234b40748ba682c3177c51c8091017a24b42ca8e9302b23b1452e815d020a10620aecc7503ea286c45f83d682a3346c6f6898a805f2aec72781cf0f9a21fc0948e651666089c01984cf005e1da449c411b894e23ec29b811a828f07c4054809d094e23ec0348147094e2b0447d89dd08f62ccc09487cd02361fa41c54147828e1fa41c5414789722f04406891b0f9a1da40948b33083d046e470847903da0fcc48d411195622aec098884501ca21dc49684a7155a28e45148ab900820444243898a82232ab425c884510f20f5447d80a900d2177c51c811b155a2b04422887911f628e455a80a900d2055c0aa83690222051c2438cd8828f002c55684b901522f0440685210f9a07d443789f518ea246a08dc4cf08f61da44ea81051236) (ReplayFast.packedGroup 6 0xadc164810f1d762fbc1b78042803f2ad471c86bf11360e9472989bd14e22fbc1ae801f00061c7c22a8aad012a18541a3401f8d7e2aec4918d3701fe302c62f8da9003e395c5e48357052e3aec36d8ecc809b1ce45f940439d9a011a01bcecf1572358c5588abb015201a46698283001633943768ced141611c46b782f91bfa00842678d1f0ed2005473c80b31a6e37a465681271c9e0f241ea8ebb0bbe10bc0178d130d9a292c04f81eb179e00dc75d8e791bd2292c65680a91c9e347c37686cd013e3b3c55c866b006a38ec2508106806f2ad471c86bf003e26f472b8bef1792336c033402f99a602a40058ce51b52317c605856b086d008600a8abb02ae008405481551b5a2ad40058ab11e0600bc52f8aad05723ca44858a0505e638341d682e90c2e12e44f186ef1e46150c44d867f012a05ac04182f3156202a4034800b15160624490814b03aa31d40d6808703c62c9401e88bc805f3b3c55c8abb015200540aa8157004236b455a86bf057238e4727800b0c2e39e46b18ce5156201a466982830dda33b42388d6f141637a41d68f0310aa1f6c62f8ebb1ca6024c12b89bd17de011c76e8edf148200dc4e58239010a08c2010cd6315622aec054806919a60a0c0058ce50dda33b450584711ade0be40aa81570c2e005473c80b31a6e37a466f8f29075a0dac727884f12162ad471c8a3b0d7e0e9472989bd17de0d7401089e31e4611dc52f889f1132226c44e808314e2377c04a8d1f005e1f2c4f184b90a861e244078c2f07e60424592402f98c236a400f8e5717920d5c14b8ebb1d9a0f24545831f0312068c39140219ac62ac455d80a900d2334c141800b19ca1bb46768a0b08e235bc17c8e39156a1afc72980b3074a26f45f7835d1bfa34dc55c8ecf052e00845e48a4b1cae365c035848b0902010c55880a900d2177c00586ed19a613dc3b286c3005e035c2e38b2d17b5010e630804e805f34dc6728c5f1b52347c3664015809a005418580a915762ac40e7800f060e2ad45cc83ab005e02d200acab1005e297c4918a391d4e02a455d8015082a07cc26781e300d234b45568c8d009a01bc49085df05e6211402183c90a1a2fcc26c83291a0e0c9c1a483dd1e02332c66a8add11be29e42178241139e253426e8149092e2552021cab1005e297c4918a391d4e02a455d801500d234b40058aad191a177c47f884500860e7c6338a0500ea274465983e7065235b44c58167088223740e640439d76358c0058ce515622aec054806919a60a0c3768ced08e235bc62f80931bd2011469b8da9005e297c4918a391d4e005468f86cd082a07cc02689210bbe1b2450587f3155a23fc4228ab51c7635c4727828900860a3c561805701522ad41478ac3060a34b417984bd07aa05dc2d8842f1a62087405881fb085a00f41a08ed500e6094a02bc26f0e55010e55d8e4f1bd2297c4918a391d4e02a420a81f3155a3234267806f1d9a24842bf82f311fe21146b18f0111be29e453f80431576393c6f485df05e6358c0bb890f03a608740e68b190186015a021c72b1b3e0f7409082c5008501d60208e5480e709845d54015805e248c4228a5f155a2ac4026806f01522aec1798cb702aa055c30b8a391d4e248447f8069002a0f240448a0501160c9c1d5807f05c500560178923108a297c5568ab1009a01bc0548abb05e632dc0aa81570c2e28e475380690bbe23fc25e808d005e248c4228a5f155a002c558804d00de02a455d82f3196e05540ab861714723a9c49088ff097a0da41838305061200545028a7100e601dc03c858f055a020c1fa83f707f221940648b9109660edc4bf8672802b01340548abb02aa055c1838309060a0da40178923108a297c556800b156201bc1798cb70c2e28e4753892111fe12f4047807700f2163c203823500ea0ab415f8ed5010608741fb83f911162b145aa822912ea25fc00a8524811f2ac455d80a900d20134017892314be2ab40378a39005a04aa046cab5140a29c403983ab05c602341ea807f0b1e08d404780a9001612cc1d081f518ea2c9462a80e310fa034a047c22902ce0fe43d688c1010610343a4408d82722be440b808f0275022e4918a3911fe2aec52f8845097a16cc01688db02ce06440648a3f159604b466a83490e45022655d83c902aa055c17980a9156a090c10d81c306d20c1c13d827904be0c2456387230872133203fc00b14e20bcc054872313c6097c6b6824f03ea00f463a8b2480f32aec39181fb07ba275c6478ac680ef0ec40fd85b080df01dc55d88550bbe248c51c8aad11fe297c422800b097a185c0378ab5073e28145388073136a046448789790a7d01de55d8a5f124628e47538aad11fe21140548513024e3234780890f11be29e453f8981038a0732039c5b3005a236c0b38191096e21f41ea80d280df02a455d81570c2e0f8c05f8a5f12463a9c55688ff108a004c1b481411e022ccc46f8a7915a6020c1fb888b091e264c4cc82050266119c29f404d95762ac401780a900d201bc3e589e314be21144918d07009a343446d8e8e80df211425e806f155a33dc52f8abb156207c451c89230bbe3a9c23281a318ea1c8c78b8df9020a0f247208b0680df0d8445a87e7068d01661b48e8680af06e46c58043999e0372017c02f0ac60472020c6150c222bfa019cabb07860f6c391402f9576)) (q (ReplayFast.packedGroup 6 0x87c31c402f802a2ad4000869f00a2120a016caad12d600b416e8611158100b64228a63155a11b44b582dd0f06136c0538dab0bde2b0200acabb1572008418f801517e5008601080011681008655d800b19ca334c14186ed19da018c0008a631c9e28e42ef8ab91ac61a7c18186c501522ad471d87df0042005455a40219916049c6b783d505f2008469a865500fa00b419c892b08f600bc73c899d052600c4036898b00661e5c000403398c236a402e89bb1a3e118c75d8ecf157237f46f48034806308c43df8abd157d00be34f8a630caa1fbc032811314f229fc46d8231096201b4408898b104220942848184805b289c1f4884f1339008655d8ab9024e0f5405480011472177c267876917ae15ac21740159576055c0548155169221140008a6314721a7c07e8a9b0029007e1268a630d3e026c46d88df0492056c12e401585de000453187ef0d3e2aec054861702ae05545a4836900ca044c61688df0462092412e84eb1775004605482ef0b6a34ec6dc400d82ae05541d58010800300340008015003e02a43358410803f2ad44198a3b0016003400a86a70c26297c3e5841108b21cb4016400d95722ba4006401181522e6469d83ac801b003455a801509ee3a42006cab115762ae400080150eaa28e435385df0c0a061c226828f18ee10c474884430c260ccc054800d01522d84335400d955a07c40fe803305ca275c0778ac70ad606cc101863e8003003400080150d4e004400f818d1e05007e558801103e20004185800d002a2aec0548ab50bda1324743809d0d7a21145b0828d1666165c2624011801a0054054800b155a007c4198010803f02a400a8aad16c2003455a894108d5004651d86130ef61cd45b086a710c2297c07f83d909660e8433d83a7147e359c48584f51afd003655c8ae9001a0004017801500423c0a006c0011572215400a8001157200bc55d8aad16c202a4794890b0bbe1dec00687550c2620cc51d86a70972007c01883d5002238fc7038a7106723b12018cabb00162ab45b080a91e52098c25c86130ef622fc006883312160bcc2ef875514761a9c2e180df049e095443c8c89007a374410e873f150229ec52a863f16aa04f41fd875d03fe2522008c7550c262aec1ea83b105a20312006c011001900be55d800115720f8c05f80150d4e02a455a8011001a050c5828e831b5a1324138803080232aec1f180bf0d4e176c02c8e8300b6381a006c613157602a415c83e3017e1a9c556877b16c200346d684c90022055c48581b51c0e32cc19c88791c7e28e476284cb0e7e2a0453d86810cfa29c421584750a022a7c26a8528805b278c0548f2912160b4c62c8c1a804b1d8c4ac80ba8043184c41986a7150a33bc0a783a314ba154437885cd11ce238c0f483b88003000455a80150eaa1a9c2f8401f94e61b4436c4001802a0004054870908d500060008ecf157237f400a8abb015237a43848ae9024e0f2400f80251cf22aec09383d515d200543aa800b0c260f242ef810519ca334c14186ed19da11c459a8ebb05a20f0c1e7804b0d4e34dc55880a91a9e07f468f8c13005e03b44c486cd19ce2bc415080b70041009655d8ab90002049c1ea8ae9002a1d5430983c90bbe041416880a90fbe1c243538aad0ef612e4012833910f23b1439f8d82804b2ae45748aad097200543bd8abb000202a409383c90c261d541ea85df020a28e43ef86a709ae11ec225891b1af21062010ccbf0091007e1ea87550c26177c0828e3f14720b443538a851d061ad443b847b125a2e74609891b11aa08c432587bf078d000605480151576055c0aa836915620bdc5b08aad013a2ccc0008a850049006e0518aba802b2aec00f801b156a20cc51d8e39008600540548ab10042133c3b48e791ac6002c672806919a60a0c3768ced08e235bc5058de905e6337c79489231e061f6c727890b155a317c52f86bf012628147298257137a2fbc01684170abe2fcc759890f182a25446338074805b297c55d8923147600b401b84d907922fcc12f834904a900de51d8ebb0afe177c023807506de3b3200dcd6315622aec054806919a60a0c0058ce50dda33b450584711ade005400f85db18be024c3f98da90086297c01080371d9a2ab4264890b1c9e00346dc8941097a347c73c8de91246013475d8a390afe177c00d802d1c7609bc1068a051966031c17889688037011469b824504ae011c222801a809b013455d40439576007c0548ab10042133c68f8769002a39e46b1800b19ca01a466982830dda33b42388d6f0166282c69b8ab91d9e0f8c289848d1c0e32cc75d8339066a177c762807b1a261fcc01b8ab51c72038416881051bd215a45d2825700e2393c056403795760f8c65980a900d2133c3b4848d0bbe10bc01e8e070672305410e80bf05de13246d68e350e89007e005803713c62ac455d80a900d212f46b18cd3050633943768ced141611c46b782f90042347c00a8e79016637a466f8f291c9e213c4858a5f0f963c8c4ed801f006e2aec00a80a914be3ca44858cdf109e1f2c4ed8f231c9e008449182f31bd22ac468f8e7900d2002c33587cb14be358c6728cd305061bb467684711ade37f465689e314160be455884cf0ed234dc55d8a390afe177c5138189181610545568c5f03ea12e46d480930aae203c0d886cd149608c46738c9b013e) (ReplayFast.packedGroup 6 0x5346e88b25021a2a0453d893f0cfe19f402980391d7a10ac23888631ade1fec6568e531ae226f45f7844f052e2f2472b8d971496024c0118c608017002c004800f109e0004559846b1572004c55d83d30002049c30b8022802700045598aad001628e435380190012003c4278001156611ac55c8013002e0a440a24019956a1d5400ac5df09ee1b3a009c00f14720024427800115661a9c54284a7144a24b45ce87550e19002e0078a3900022acc35387550016298c30e8173022e2cf2005c00b00022acc2ef875500a9002e0008ab30c26008c71d8ab51bd20004559804b1ac200ac6728cd305061bb467684711ade1f6c0078009109e00441798e790eaa184c2358ecf1d7637f47278c61012636a412b8a4b048a2f3c764829f137a2fbc14b8cdb1792147c72b81c91b2e0cf400c800b034d004655986a7150a2e5c1e2854f16dd00362ef800115661d543098ab5149a13dc764800d004a00f458983a6801f00240008ab30d4e0a3c55a8a4d09ee1a1a006cab509ee000455987550c2602ec6c083a702021eca004c00905e6000455982d90d4e29a42a58aad0ef6221a005cd8b052900263cd8001801a000407b80090016000455d80a9002a003449182b9007231a462b80b880170024007800b0036000434f800d0022248c07f4011802a0024007800d0022000455a80270bb5002e00480151576055c0aa8e49001a2aec00a800902aa055c02c8ab500021a7c07f8931049a003c05482b914d628ec73f800b0c2e12f478183c9119a237c6978c5302b602ac114400f957602a400a82b9000200342fa89230bbe00e44888b991e06003c14d82990822008407d4009955a004c000800d035202a415c8a6b124632dc118800b095a02a415c8001001a248c01c86970f0617d439a84bd087e184c30b8a6f08aa105c0048cde8027002c00680010152005415c885503522aec4918039136a144c1ea86171d8a025a006c015157221540008a630152005415c869f157228e400f8015000200340098aad15762ae41f180bf0c2e050c0ab80590bc6270c55a8a3914c61a7c7818e4907d2019449b893514fe231453c895d1466143a00fc513069a381a009ca630d3e142c052400d801a2aec00a8ab907c602fc0098b891c91004e55d8015001a2ae41f180bf01520ae400080390672381c0ab8059156a3c5c00f8f028023215400a400d802a2ae442a8ab9002a0004054800d0a26381c19c869f0572298c73e400d9576050c2ef81570c2e0004556850b002a2ae41f180bf015200b44da83d50026000455686171576050c2ef869f0152005415c8a39157226d41ea8011005e00340c38ab915760ccc0008a630152005415c815707c602fc0ea80610759004e09a83ac80232aec00a8ab9136a0f540008aad0a1602a455a8db90022004c09a402d8002002c30b8abb028602a400a82b915720f8c11f80bf005a2ad45318dbf006500be53187690c1237143068516805b055c0a0836b166608d409240158002370c574800b000200b400a802913c6184c3bb826514d61a642fa874101a2248c6884015957600040168015005e00c455a80010d3e2aec05482f319be3c8414d8299006a2ccc020403580022aec054800b19be3ca414e829b0532242c68a8b3318fe29341f38037055e15da018c015015219aa017c19f014100b6017802d002a2aec55c833300622ad43aa800b0c26000455d80a919be3ca414e829b0532242c5998c7f0bbe293423d8eb3031605a410b4031805e0054054866a805f000401687770d322a1446a8551015d00b6000869f1576005455c8333005e00c455a8a3b005a00dc0208ab9005e00b40058abb00622ad400080151066298c19980a90069010600080a919be2fcc759841b1a5a177c73d8040806f000405489ef010100d6794847b121615f2016c01500622ad44198a3b0002298c34f8abb066602a400588fb005a268c03e899f096200d41d98d1b02a214242ea815b16e21bcc3b388df11ba22643c2818f151100c600a80a9051e0bdc005801515760ccc01b8b5f00021a7c53180a9005a268c32a8845051e0bbc60385df17e6049c7598a3900fa048c0184037802a000434f800b14c62aec054802d13461954422828f05de301c2ef8bf308f63acc0368a3900fa00c201acabb1b7e033453888fb14c60ccc04d806d13d2277438c87ef0bbe158c082863b0ece1d8424f8315045214245f3402f802a2aec0aa815701520eb430b802f0002035406586170d3e28e408a88ac805f002c55d8001002a211455c83330fde28e4089802f046201b438c82f0805f298c34f80fc802b002c000802f002a184c3bb89e304ca3cb401481db022600d2017c037005e2ae400a800114c6002c01487550c262aec0548cdf1e52049c427890b07aa0f242ef8a39020a3ad40184037805e000400a8a63006e2aec0aa8157005e02a41b54037956a28ec6df8e0110660ce4000800b0052184c55d80a91e52242c63f899f14e201b438c8e3e805f005400087770d3e159200ac015005e00d6000892319be213c01c402f802a000406c402181322ad200acabb1572008418f80150c2e2fca00ac02f002a2ad4010800b000236fc4198abb01523ca41e4890b13d631fc036820f046100ce556846d0f0612e42858909014e22fc5b889bf0812226444e867f136601b44f4814902de))) (q (q (ReplayFast.packedGroup 3 0x6004800f109e000400580111e06148c556400b801a002c0098ab500022acc51d86a70eaa0052009c03b1cee2aea006c00115661d5401586131576002c1e48009001e213c353846b15720c7c009800d0eee298c01481731b7e34641de88cf18b225b2006c0011566184c011800115662ac40098abb001e0024427846b1572002c1e48aad001a2aec0008ab300120c7c2ef8a390eaa184c1e482a91cee086c27682ab054600fc14682911ba2089c759805f06be00741c7401380022acc015800f0012213c0088e7908d63b3c2ef8ce519a60a0c3768ced0eaa184c0058dfd1c9e2aec0258de91ac22ad471d8e77007a) (ReplayFast.packedGroup 2 0x1a9c09b400b800e1e6a004c009000e2aca004c009000e002c3ab80050181002e0058ab51c2e001c559400b801a184c004800b0cd603cc6938aad004500360038ab28017001c5598a84801300240038ab28013001c0048aad0eae1a9c30986948013001c3cd830b0012001460c829308d500260028ab5048d)) (q (ReplayFast.packedGroup 1 0xbac57a829308d500265568003156a0014005846b109e0bdc07985228007000c55a84f7149a1a9c3434003801619ac69380f3155a002455d80050006) (ReplayFast.packedGroup 0 0xaaf0002000c0038ab2800700140018247001200140018ab50016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80420008090000000a0002000000004000000084024000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80420008090000000a0002000000004000000084024000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80420008090000000a0002000000004000000084024000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 77, 86, 91, 122, 157, 173, 175, 204, 207, 215, 229, 234, 243] 0x80420008090000000a0002000000004000000084024000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
