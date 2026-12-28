import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19224444809) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2844e81d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bf)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1021842f85d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x18e31461883)) (.fork (leaf 0xf21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1021e42c839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x17a2e45a835)) (.fork (leaf 0xba1542681d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e638c698b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x13225c4a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0xe61ac33863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16629c51883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422744d81d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2a81d) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a899)) (.fork (leaf 0x19626c45883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x106151) (leaf 0x87)) (.fork (leaf 0x1111a7) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23746689d)) (.fork (leaf 0x10d18f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3646a855)) (.fork (leaf 0x102a03) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18c7112ae)) (leaf 0x1ea2d452835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15e2444788b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4781f) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be35c6785f)) (.fork (leaf 0x13625449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21742d84d) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0x124818))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1161ef)) (.fork (leaf 0x17a2744a81d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842c821) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c436869) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c631c61883)) (.fork (leaf 0xe21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x17a2d452895)) (.fork (leaf 0x10c15d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744680d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea39452865)) (.fork (leaf 0x1422644a889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b44682d) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x112a23)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x122814))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x20220438841) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x15587a)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43282d) (leaf 0x12589a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10e1d1)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5d03a)) (.fork (leaf 0x1d22a453889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b7)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x116a2b)) (.fork (leaf 0x13a2644a893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x123816))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c698c7)) (.fork (leaf 0x10ea1b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x16e2d459893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13a2544681d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda19422825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e470881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1021842e851) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c6384f)) (.fork (leaf 0x108a0f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32829) (leaf 0xc758723e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1722d44a835)) (.fork (leaf 0xfa1742681d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x104131) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc35867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c31823) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2744d895) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d63346584b)) (.fork (leaf 0xda1ac2682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da39471865)) (.fork (leaf 0x16e27c4b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5602c)) (.fork (leaf 0x1622a453889) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431823) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x11218f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021f43685d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2b3)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a625449883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744a88d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c63897)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744681d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x85)) (.fork (leaf 0x16e2bc53827) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746d89d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1021c428831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0x120810))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1b235462855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1578fe)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0x12681c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1bc33827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5989b)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61cc29833) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c69897)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742a84d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c31847) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431843) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224447889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61d439853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16629451883) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0x121892))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744d88d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bb)) (leaf 0x16e2cc53897)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e23c4580f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x1021e43b859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45788f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1a432825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846f8d1)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x107147) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x20230440841)) (.fork (leaf 0x10e1b1) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15226444809) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a88d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744c895) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f470881)) (.fork (leaf 0x10f1a5) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x63e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1021842f859) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(finish h)⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0x10316d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xde1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1da39452865)) (.fork (leaf 0x1422644b889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc29833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0xce595242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043f841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d638c61863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc32855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x107151) (leaf 0x4f01e)) (.fork (leaf 0x15229c52889) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1d439853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3746a855)) (.fork (leaf 0x104a07) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [117, 97, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18ff1862e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e27c4888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110a1f)) (.fork (leaf 0x15a29451825) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21742d81d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623445883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439835) (leaf 0x12b826))) (.fork (.fork (leaf 0xc214426811) (leaf 0x5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10218428821) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3446784f)) (.fork (leaf 0x1021c434851) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f899) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x17a2d44a835)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e26c4781f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xce18c23827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ca31452865)) (.fork (leaf 0x1722644a889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61cc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61b435863) (leaf 0x122894))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744d88d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c698c7)) (.fork (leaf 0x20220430841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c4568a9) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1558fa)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x6704e)) (.fork (leaf 0x1622a452889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431823) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3746689d)) (.fork (leaf 0x14224447889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc29833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b9)) (leaf 0x1722dc53897)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c69893)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0x123896))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae34c63897)) (.fork (leaf 0x110a1f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21742d855) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b435865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10d1ef)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023c470881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c43786d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xee1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22644b889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1942a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b44682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2744d895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220438861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x1762dc59833)) (.fork (leaf 0x1ba1742d84d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2444688b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1ea1d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5702e)) (.fork (leaf 0x1722a453889) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x11518f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61d439833) (leaf 0x128820))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b5)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3646b897)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b448831) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 2 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x1e62d459893)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23746a8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433849) (leaf 0x120890))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18bf102ae)) (leaf 0x16a2944a835)) (.fork (leaf 0xfe17c2d84f) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee19c23827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be3646b8c7)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742a81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6b056)) (.fork (leaf 0x1722c454889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b899)) (.fork (leaf 0xe619431823) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bd)) (leaf 0x17e2dc53897)) (.fork (leaf 0x10815f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x10f1d3)) (.fork (leaf 0x1021e434859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452825) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba15426845)) (.fork (leaf 0x1101b1) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc068068300860b2e6c29b8366860726b44db83f882a7054c80b430182a64052175c2eb17390bfe53a8b9e85fb243c49942fb8e7230bc39d42f992ae253449a42ed94ba29241fd42eb877a300c1df42e995fa2b2a173cb970a6e08fa166cfbd098e3efa165d0010b52400a164c975186625ca163c93318b624c2162ca1f1759054e808815320250b0e40f881d02450af64da82bc85832e4c37786ff0e710afe40d881902450abe52482ae857b26cc09141f783ee2e5a15dc97b12fa2eb2081c10302510ae65ad8b6117590ace24a8c03092d0abe52a8a5d173a0e5c1fd42a9973e281463389fe854f21dc5cc422384462e7214bcafd05272414565426d973609b4602836684db0dac5cd426788622e6a131c69f173d03065cf869f0181097624884990106130c092425b972e062c299818c820f27f40838a0284932d8c4234247831612c2121c80d168a2ca211fc1f1172d08e64bf8979025108be52f8a67175908865068220844b0e841d18120844704244f18221942204a210dc133026a049210acb63173d084e4b88b9a82132e744ef810913c508461cc83950241067618f819c841f0dc41bb8124841b40cc8214195832a3a32105c1951d1508260ca8e88840f06547434205832a3a120acc1591b4907ae0ac8da283d305646d041e782b2367a0f2c1591b3905760ae8d9683c705746ca41d382ba364a0e8c15d1b21073e0ae8d8e82c305846bc41cd82c235da0e5c1611ae907260b08d72838b05846b841bf801635a20dec1931a2506e60c98d10836f064c68741b5832634320d9c0f319e105f60be8ce0834305f466f418f831e334a0cbc18f19a1057e661819702be32d20cfc197196103065c780c0833b10341fd419b82562e4a0cace8100023a0a0c8c98d13222eb20c6c1ed172d05ee5468a8f024505e66748ceb01631a2c0588b9c82c335b409e8d6e82bb362c6c6815b8f1a06345cb41599b3205346cd41578d962e62089cd591aae2f7469640f59a82044c6a1400b8016354c6a08d43023a002c0b381931aa603d46818d131a4a002c0c980f31aa603d46aa8d391a7634b46908d110336340208ecd1717b6346207acd431a8233e45e88cfa8017067407a81931a2a059c683819119ee05f4673811d02b2056c0ae816102ae002c820903f18ed002e0058c8482af055c649416182f232720aec1611955056e0ae8cba82b30564665411d82f6336207ac19302ce03cc0be818f1a5234ac68b8d191a26340c6828cf919f633cc6708cd3023a057c0ad8cb3196a32bc65180f5194104766618cbd197e04740ca419d8326059c0798d3d1a7e34b40cc8d251a2634140cdccf119d22f2c67541999a5a345c5eb8d18832f065c64f81371941065e0ad8ca2832b1c9c5c941939a120514685416781e6064467a40f3832606540b3815f02b633146638cbf196632d46578ca301e632820cac18f19a9064e0be8ce2832306440c7817b19ad06460be8ce4831f33340018cce82fb336c09d8cdc82f705640b38cc882b305740ac8cb882bb05840ae8ca882c305e40b08c9a82f305e40bd903f207a31d20bdc00b190505e60ab8c9082cf05640af8cb682b305740ac8ca682bb05840ae8c9882c305840b3903d207631ca0b3c00b190105860ab8c8e82bf05640ad8ca482b305740ac8c9682bb05740af903b207231c20afc00b18fd05760ab8c8c82b7056464a815b02ba40dc81a8c6c82bb002c63d415b82ae32220acc15902b640e481b8c6e82b7002c63e41599916055e5c78c8680172e2c63c40098012309c00541558012309400541538012308c005415180123084005414f8012305c005400780122ff40054005800a2ef4003414d800a2eec0034145800a2ee40034003800a2edc003400180022ed4001413d80022ecc001413b80022ec4001413780022ebc001412997222e345d44125971e2e2c5d34123971a2e445d2412197162e3c5d1411b80162e04004411996fa002a08acb1100150436586800a82172c2c005410991f2001a083c8f3000d04163cb800682071ac400341018d46001a07fc665000d03f6330800681f7196c00340f98cb2001a07bc60d000503d6305800281e7182400140f1800e181c00240e9800e181400240dd800e180c00240db800e180400240d9800e17fc00240d7800e17f400240d5800617dc00040d3800617d400040d1800617cc00040cf800617c400040cd800617bc00040cb8b7e0022064c5bd0011031622280088187110c00440bf8622001205bc30d000902d6185800481670c240024097860e001204ac3030009024e180800481230bfc002408f858a0002046c2bf0011022e0d08004810f067c0024085833a0012041c19b000902060cc800480ff065c002407d8326001203dc191000901e60af800080ef0574000406b81ba001202fc0db0009016606c800480af035c002404f81aa0012022c0d30009010e0688004807f033c002403b819a001201cc0cb000900de0498000806b022c0004033810e0012018c085000900be0418004805b01fc002402b80fa0012014c07b0009009e03c8004804b01dc0024023806a0002010c0290001007e0028027000d00760028025000d006e0028023000d00660028021000d005e002801f000d0056002801d000d004e00080170005004600080150005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x6d42408e6c836b110c73d41a1840e06842408e6a8343110c73c419f833e07a40738d8303a5067e6d38dac832f065c0f381d1039236020cbcda71b5505e60da841d02f206840cb819f088910ee5458775101a136a17fc2ff172610ec5cd8a71173d06fe2ca85ab0b4e06fa133c90f122a241413383f880e704ec05e807282c704f40d7818502c5150e09d867b0ced05560aa8b7686d704f422a816b02c5026609d80e1017a0262151c1550546175a0edc4c506d500260048b7e83470534262818103f605c40d141d9972a07645f081da825704ac0974107820e2e7a164c2c91735037e0a280de87730ee45ce453580022342295c00511fd14a60aa85d68a4f21d45cc452590e22e62291c1450d6914864f28b9c8a2f27fc5cf451193c22e72167c001059d14264f18b9c8a0f053c54044f992ea2e6a279c973173513a64b78b9a89c704f40b143bb87762e721dec3bd17390f061e08b9c889b053c22643bf877e2e72270c13b013100f609b803c83e707cc5cb41ef83de2e5a0efc1df1729137e0ec8b948113000c04441d583aa2e5226ec1db172907760ee8b9489b704f43b3436586ca2e6a26cc15516ed0db61b68b9a86c70d8c5cd44d794062e7a26ac8771731049e0938b9289a31ce45c944cf827619da252c73d1725072e3998b92836f21cc5cc418f90de2e6208ec0090bc1015602a8b9481cf072c0738d610226355c6ac8d630e92350c6a38d31031e345c0ab8d1881cf12940db8d431a8204740db8d41094a039c0c78d331a3606d420e81790342065c222819f195a2f04657411d9a5a34c408e818e81cf345c0738d18899b3d1c1a78f48899721c45cc41d783ae2e52264c0ef01da04820fbcb9702fe07ec0fb445b88b60482096c12d172512b65678c5d158d11162228cc0836f06dc6a542cb8596401a253c2cb200912960db8d4c82f305e4676441d883a33f2251cb9d11c2295c4ef44a19fc214fc7f1449f84a22f9c12a449d8a7214ac5d543799de60de477a41ed82760e640f6448d9c52216c715448b9e8e284c7a444899c52218471544878c5624e2242c21108221002241c0050249120673381931cc911ee71b8e2917f638aa23bcef313023bd2239c3f917aa100a238c8a910dd11be36a886e88db062c25c446b844a1612225c0710c8a2e4a204c239081204a20fac1f5172d11260c988a111462e5c5c9853d00de0632223c18711422e5a215cb3f16722eb21f4c3ff18120fe21b4cb9b062a10c41f442b785c6169c2484249941e282c5d641bf965a267c5ce41b9880e10ac20141b38d3609220ccc537035214120c9cb9903260adc4568b96832722bc5c941678d361cca0b0c3cd14262e720aec3691735056609b86128223130415940f5920a2b7449d40f39de60e2477a400b888e11240ac815d02fa36240b081b90366002c0798167032635a46ab8d6b1a2e066407a8d191ab21b6c67540f599e2341407a8d191a2e35646ab8cf919f6044438f8b9281eb344c6808d111a4e34e407a8d4e836706cc69081bf022634d20dcc1bf022606e469c8d51001635aa224cda71b61111e6e18db4839b369c6d7417d839a111c0db8d5102fa06e469d44479ace06dc6a58d411a8635946ac8bdf1aad06de0be8d371a6a06640c7c15f1a3905f60af81b31a45057e0db8447089205f40c7844502bd11260bc8cee888f107467f4445888e11145c98cbd0c8a32fa223cb9b088e11145c98cbf0c8632f2223cb97197e01d465e4445997a01c465f44439ce6001c73a44419d5a0014757443f9d7610fc75d832d1d7910fe5cd89091d7910de21f8b931ef610dc7be443f9ef60bfc7be443d9fae2b9c7ec4433a046055481241bda056002481641b98366349c0de841d02ce340a0d9c1b9086605e40d94433883a3402214cb9f08523a8417b8e9e88532e6c74f88ed1d41109e227825c884b06040fd81f4883f2e5c0ff8061047d107667c826319f5106e6ab8d590eaa1d4409441f19dda3c047818ef31dea3b9c6078edc83db029404c407b972e07b403d81f0882f2d0c4038b2e8813236c49d43f790ae215411c43f5959e317c56443f39f7a13347df43f1973a0fbc63189e487df27745ce43ed964e318c59743eb807200fc12743e99736083c092806304d90f9e5428a87024504065c9873702020f963a1812887c7089c114812087c30a745ca43dd972a05bc0fd81dc80e708a404c407180e601c45cb43db8a1e116424843d989260f0e26184c502490ede284851317550ece4c5899502510ebe5ce88e1148626945a0839282032e4c39b81010e650ea603e808b096d0e4e4ef8b9c871b09f4092438b95ba24345644383849e2f1c129436b82e20aca1b3c4c502e2125a1afc4bb17d212d2039c0730c8e2e6a1abc7570eb22eb21aacb9717360c1429b82e706c607b4049807b024901060208b9486a71af451e42cba002400c1658b4717390d465cc88a3102a21d21a7ca23143a04a21a3c90d151a2b221a2c5a707710d0e4338bac868328045cf433f86ce2e6a19ecde11bed0a0671482811c550cee5358a3c825f04bc5c9432f93ce2e7218ecb9703ee2fa411f4319857624d218bc987062d05467f581511fd90c5e3a38a8082632e4c1568130862304c45c9430f8252236c4f3412b97262f3c095430d87fa30441fc430b9e2e3cb2184cf87029e3e22183cafd15a5)) (q (ReplayFast.packedGroup 6 0x2b7433546a1927224ec3158ae703ad1a7e57e8b9682ab2b840aa469d85b61a5a325c1230f0a192a34bc2f5059d1a56025803c8c6708e43198128810f021c0924691847204a446e893a8d170dfc09246818b661612004cb61001119f61668fc28cf702b433146779f623f022d0c15b109d065e71488651c55057e2d085288227057c08981968ceb3b4477346739bb6080c6ee4671972a04942f7804d09bd041e5cd897f020d19be6be81771af5192e0bd864a896b12d460284b88cdb21a4094466b95ce19745ca4669839a07aa333ce011c11199602384de8cc705d41264661826a2e4a32dca8d0cb5197e71488691c5519760ba8496820b2134082884680132be4004465b91aa14d232cc541172d195e1958325024113a605d80de84272e6c2748c590425195631a84e88ca73c74792462d9f5e0b342e98fb51f8618b2328ce8f05ca3a42314ce8f11c63a42260c4c10c51193e5b1869b03660414426464790a6191a326c4db0245192e091876b09b5191e42c8bac8c8b3cfc7aa409b81361382320cf551ecd18f62188b9281d701b40754639973608e409488e709f118de20883fa8c67237449b4107820e2e6a318cfa71f6a3f0a0b0c161024918be7f085411fc518b62b1843702a615a40e6830103d518a625f8baa8c4f215c094462582b612c2310c3ff18160fea30fce091c39041e0838c59173618dc57e82128c3724d46298936820f2e6c31b8afd09d1040e5cf8b930d36135c083810309a103d611c812911ba03d2296c4bf0a5a12e230cc67d099d185e3c48855109d03fe49980ff12750c3e5ce822304421a1c187461597261d0434884d08c27143c0cc4611973a23845ab839284cb1a5c267426184c209940c6411595e62b54568410d821a0454565460f95e62b5c56844df972a137c5f181de8bc708e443185e28c1b08c411685e68c1718740ac460983560482303c45508a60482302c12107c61802301c169030e138a300c169034a138a2ffcafd158d116e0c9852680a32e540ff805103b1116622c845a8bfb05d428e82e3056e306424740eb808e03ac0d3803c8bf72e742cc80a5077117e611a8233024117de16d82ce8beb061427145f3972a14740ba85f183aa2fb40eb45ef83f607fc09245ed815a0ee22f5c5930b0917a614e8350809301240d8803c8bcf0cc419981208bcb2a2454581228bc70aec42e82388bc32a242efc8e90a6917767d08fb2840f3e5c7b982068bb73d347af45bb9e423cf22bccf211e6d157e77c8f0e83430684771455b9d9a3b8a221cecd1dd110fe221843e8aaf38bc72245539c5e392a2a8c43d1c31153e7028e188a9b381470f4433886637da0e2c1c51ba5152e6dc8dd28a9307146e644819b723732220c4410abe3d3a220c4290ab63ce2214c4290aae3c8a214c2050aa63c42102c1d109023bea0e8c1a108823b920d0c429034207441028e96885310a476741a18a9206842a88e5c8a93151c2a78e468a8f15142a68e308a8b10f42a58e1a887b10f42a48e06887b10cc2a38df8886707942a28de283cb07140f28dce838b073c0e28dba862f29440a78316859729e432b40c78b76031a0afc15f0af1065e0af8d47032e10f46af41cf82be073c2198d4882a30544165456d82a215b22b1c5630ad917667dd8fc88baf3ee47e445d59f763f1a2e9cfb91f8d17467ce8fac8b8b3e747d545c39ed6082a2e0cf451eb516fe7a18f5a8b7b3d147ac45b99e863d622dacf171e5d16be7778f048b533bc4782459b9dde3c1a2cbcef11e0d162e0f48ed8832b39440ca45879ca606522c1ce271c7516067128e3a8aff389c71e457d9bfe3842005c00b1bdd15ee0058dec8af3351c0e7415f8af2057c68f45799a3634ca0ded01b037907ae80c81bc83c7406c80f41cda032407a073c0e71bad067e0738dd48017039c0058dd882fb067c6de40e78af207340f581e301ce05f46c34579833e37022b9c19f1b7d06f680e81bc82a7403c0a942cb9ffe0b2a2b6cffd0595129e7fd84a68ad33fe425341519faa05422b1cfd302a111167e88444886f3f3c222441d9f9a1072105cf79041508267bb820886133dd418484371f010c261848f8c8abf3cd42adcf1f0aaf3c342a9cef709033b84220c4291d9507a674e81e883cf3a6c0f341d39d32074a21fce9503a110a6102843f08823a4c2148ea288831104758443f887e3afa0cace630329072673081c8836b397c0da44439cb60682102c551040a110c72c84811cd1110e2218e768aa3390c2a7ce2d0a9b385c2a5ce030a9337d42a3cddf0a8b372c0f2c1c51b6d073e6ae8196838b10f42a281e5039e35fc6ad81c48a8b369c6d4443d9a8a10ce68d8d2e82f332bc0bc420d995a05e20dec20d037a10cc81441bd837a40c2106c20d087a10cc813443d837a40ba0a8c1511fd210f47ef415182a23fca222c4451fce10f47ee444582a23fc220ec41d1fca10f47ed441d82a23fba105c20b086e3e12105c3091f21082610484371f0508261848f8e840f081c21b8f7e840f0c247c541e983d2081c2148eaa840f110475c41e9887e3b1a0f3c1e703d210a475441e988823ada0f3c43f1d89074e0e981e708523a9a0f3c4411d69074e21f8ec283a307440e984291d49074e2208eb283a310fc7604195832a07442408e7083a3110c73f41c9841607242408e6e8393110c73e41b58412) (q (ReplayFast.packedGroup 6 0x1dbe714828d1c551d2e4908923057d160e451818e8aff160c2bf8e291c5638845fd8e148e2b290c4d28a3c8ba31b34368817a8417055c29241d3841617420dac1b503a519660738dea8ba31c542e841e98e2a3ea20f3c1e70c5207a476d453f83ce3b5a29ac1e71da908267b4820888f32d9c5cf43558a7e2e6c5818658853b0a745ca403380660d52069c0d30a6911d623a84790edd1c1e35d87068d3b0c941ca869c8de3267c3a545ed973a169c2f646b1835e1bc232dc90d0cb5180e1728a9f02ea16ac24845e193661782191c1a50c050126191804888db16cc2364327864e1ec21f9c0670d610c4e2338312843b3ef47df83f304391bfe37f8b9c801329b4004454b8ae6152a3e0c9231242048a3dfc8e115ba24ca3decb4516591eee5b18b2c8f73118c23281208f6f202c594406d80da0d8a3dac62312711ece125817517291ec623186968f5f3d9c1044243951e090a3d6c92302f62c9a3d5c5f702411ea64cf8b45100e1ab226bcb9f133e2d8c26b47a3933e1e8a3d3c77509b51e965aa84d88f4705ec3a5cb45100e1d2a22ec45d08be04823cac431080917165c9812d178604ba250c4a10b891ac607181a70d6107960f28433067a19cc6e346438f2a2e7c2458b9c80eb01d43218b968f432e4c0968bc506211e7e01c803f04a11c667a883098e323d8c184479d95623efa3cdc05700d609423ccc04500b209423cbc8131022048a224c01d003600541c684488f2b3d1c1e98f48828335646ab81410db62e4a3c0c0450f011e4e4518b9287c32e641f08791836e313c29246419e7e1904104453587ce236429a478f95e609223c6c47717351e0e7798c0f1de90e1e4c083871735176e2ed82068f030164127477f9732226c44085268efb24145738ad08ef310345ce47779732063c61f84d48ee72134623884a830713140c184b48ee3201434c8618865b0cb44848b9a8edf0f0c3b4c24d009e094a3b3ce15091a1d9670e8e328d7f169c05682568c6310dc38a863083e307c435f4425884a2e5a274c04d03fe0782224c21b09d10e3613d838c888f26bc34c84ce873b111c2244313873a0b5c1898696884f169c170842688f738e423d8e151c390bee17d8b9289a7065c32f8128843b134c5d54219843208745d5476381c2038c09047618e2a3e9a3afc53703190ebe05683ae8ebb2ffc1de475b8d0a04a23acc53309611b6636c86d702451d5e5ce82e10e911d465258a4307791d3640a874b96c62cca3a4cb9d07822f241dd4747829e2eb23a2c8a3108d1d0603783048e672e5c399803397362e5c0328537067e00cc173412b80c604aa39ec8850d121c4a39dcb4316651ce65cb81f3178607d239bc1690e6b0a64126473380de0d52150c2a104991cb65cc8193102a063a395c41f17251ca6156818c8e4f02ac1de403b833600ec09347258b9e067210fcb9b08ee3bf210bcddb1bba085c10f812487cb1d041f24081849a0204128444b817e049203ac07508962e6a286c50d056d1b0e7d785d30ac6054c7da8fc3086e15a418086c28e470164022824a85ef23b417b8b9a8e43165434046c78b320ee2355cb97030207ec0f946a994a2296c5d6462d973a2d143554511973a1aa428845c397321b24265417d8cde37245cb8b951b6a19cc0be8dd11bc90836106862c89431b1c2e1420789421b1c103441d841a1072184c6c7061115ce3378572887f18a421f41d38c52074a2a3c66f02f2151c72541e78c52079a2c5c6290b151c7e337817c838b05e433781c481cf19bc073442982f218a433784291e6d0746337862902f207420d0c1790cde18a40d045518cde05e42a845458cde05e42a2420582f219bc31482051e1d15260bc866f0a911c760bc866f0a8e3912219c66f02f210ca0f2c66f02f207920e7c66f02f2073a089c66f02f2044a21ec66f02f210f470f457d801615f22b1c20d0ac5054610681508adb08342b64445841a111221bc20d086d174625085d08b8b12842e242098d8e0822105c6c71eda082a38cc4a11f311c562508f9a8b6f1b0436281228a5f296c26c42e591c60b945ce42b18b6e14bc21a82b10b9a0472386c6c10d8a05ea0c4c18909c513c62788ae715951c1e44287068e1704941e182e1092500b60eb802d03b911c62388b988def2e7409186f711aa0e4a384c5031f951c1e454887a8dff144462985088def269c4d481228de314cc0c3818c8ddf2e4c072812c8dd72e5402982990be51b9e71482911c551b9618d832102411b8640a8b63164d0d065cf8b630d260d0236fcb9d08220baa36dcd590e92355a1bacb99102a2e64451886e86e70dcc1ba8baa8da7299451e46cf91c60ed40588392815f02b405783928d97029c13e82548cf7169c33d46bf9dbe2e6c7808f030ca30de47738ec91da115ee0a9856906021b0a0cfc8491892211a005c66f0af6067c6e3862f0d7e002a0cfc19f001518be3398db289433e4c5488f94841b12845cd8fe30c5e1a7a0bcc1790c560832314c6290ca22e72363cf7114ba3dba361d02103791afe0be80e68d7b14c428246b984720ecc13646b782ea075a2a0c5410a662b4235ac6cf0da6048a359ca8316651ac6023803c8d5f134407d81ca8d5b2d8c59646ab973a238c34483928d5330d419746a7972604a431a81008d4b2e4c3a0868f09a10176020805d00791a8e29985048cd7) (ReplayFast.packedGroup 6 0x1e5c4518776918311441e188c090ff05d443f491787ce2b3a48acde5118d24465658c69158d242e22888b892133bf446548ff89020cf247ec22d0462048247dc16f03bd23e602a8053126523de7928f3a8813295420444e589ca3efa128c8150eed093e1278be104a123d619e8e0a91e712b440dc81b15951a3e19e854e894b1a3c25246698cd223c620e88ef894e0c02476cefd11963c921bfcef306fe3bd2232cb4108c923ae02581d891cb19bc00284d2916b382c45a48e3902e237e5cc88d991421dda469c005083523460da8e0b1c9222d670a87671c3a22d2467cf3b0e3123365a08b32912739240da409d813a138212bc38d04ad22466968b931a821b6c2a84889886e15ea0a5c14b1755164614d859089cf16540ba851d08ba1242272c4e509ce0492204c2390811038e31189348093019c07180488beb08cc2fa455f9486243c51e43f9844a0fe20d0c1a103a2157c1bc8ec890e7106429448138ab6157a407c0f902511ede5a287b6901b2e4c537869b09a1138e0b684e28f172cdc59645118ba6144238bc78b09b51c46409871081fb03f438b479b902a2e62388c6990f35056631f81588bbf23642ef46118d12184237bc62b0d4b295447089328cb3054425386588c372b744828ad28a233b7476981f11dce231410f8f290c351196470839284471444111416982d21192252c0e901ba0f942528c310d4919be71482911c5518a661c84a48c373cfc4658f551e4a18a2204c61b0c461022220c1750881016e406880f0ded0106020805a81f703ec388465982a60c0433446299e761ebc7a8876106123ed47d18fc31f6215b47e08153088a19a42b4c569060111062d58b410921081e14e852483cb222443981e482f3224443988890cb2081c31481790cde11047af46c391261b0a106c8930419157e448855e8a8f21cc44485468b6b22442da430b91220c2a0e2c873038910a644888731112196421441a190e622240d0455190e622242a8454590e622242a2454990e6152238ec87311121c72219c873111210ca089c87302250cf6444833c887b2224439843c8afb22242be400b9112002c6ff8e1282a7224c0a9430191260c02465c8911e2523264448dfc918f22246fd48c591223c52461c29503fa0772183cadd15062414183461194aa1842460c1750b2a126a02dc05b007922fe1fd8bd90805189e42a8626917b05ac27148bb809620ea45cc1750b2a1242353c4c907f11856364887a840b2e4c35d8a6f0c2a1a9a0e8c889112221cc0e8855f112e08122bdc8930ada15ea45bc2811c29001e0038baa916b38d4700854e91672d040568b9c916322244398549067a18bc21945538aa606d2457c81d151e1fa2456cae7159122a65a187b6914f2b745418ac8913302fc0458124903f05d440f48979dba1e0c76f4893a01211e480548919e1222447848b9f13463c2a448cb9d07363c2a446ce2308f5222e5c983c3007610b421a84c08e831d045cd471b8e2e30ac38d463d82ae1aec31e830c85230a4414681248beb05ac2fa48899be237cc40bc8171731125624c8be70929218652a8860910f105443a46319eaa18c2304c7611f6906b60d686088aaf155c21f48838af2176a43fc59504a51b2e0ba82990d9521e62008c0d07fd21de21880e507f921d621880e508010e961d283f88ef31ec44d6899f0ef210020b1c16d02c5073e0e788739a2e055c68c48718a6a3baa1f7cb9d14aa1a241f746318f5e18c232ec50f0cb921be20880e507fd21b648689130245218e0ba87d6841f083c1438372839f073c08986db1a85218630e893890bb06b40d5822490b701540298938908f0494170825c908b2e6444284ca908706d47198e48908305ac24840578772015c1e041b58cb206d221fc659087d072632c81c88b0f19642c341958cb206520e8c65903a1068632c81a0840b1964102448f8b4e05d42478c19092120f6090816b0c0e0f0c159483b81de019c01e458f8b12163c3e748338b1e14a20f8ceed03e120c64d68b26905f1aec442887a90532a1c3d3482582e6131424b46679c6e11ec2468666903f169c126481b95ce2a54548849090133bcc4c28ef48b23164429448059de63bd4079868a8447088c5ce475b814e043a111c75b0445112605384488a232e7450685108fff09fc13c8baa8ffb004c0078224848f0d5412347fb81761e822a1c68d0a851fe60ad84da8fef21f444e84d48feb2b5c57a8ad28fe7203440781228fe33bcc1d98ef48fdf2e6c29e806f06c51fb6573890f15911fae29e82468fd31ec459347e78b56164c59746599cae0a7472a40e78cb2039c3f28dd081cf039c6f447e59bb637746e48bf31b8d1f8e362860a8fc3179432647df872e18da3eec8a117311f6e2d58b4107790236126808d049d1f6635d8b9288cb089c23281888faf02b414c824d0fab2fd412543bf926e30ac49d4095812202541df47d3817e02d41df47519486292c3a886d181660ee2178c2f1059d091e2d982468d9b1b3436881228fa32e6c037843106c51f3e10081fd17551e7e54182c316651e6e33f84ce8f331e643cd879f01bd0096012802f03dd1f267e18f3f1f6a3d543d787608f8736d42a58b951bca379c3398dc709010b1645186bb10f501d650b82c480e301d40388b9285ef0bdc5cf47b1936e2e7a288c8df0a2109561298bcd04a9)))) (q (q (ReplayFast.packedGroup 6 0x260c3b241bd8a16172414f81bc8e6b1d841848fb51f463f0c4e3468b82ea1cd21c4c3890d15278e4f18740867f0cfc4f1c09306c512f617984bc93c3056c0d94319920a0c623e2c1930f89277e11286a6820729a408149c585862ca21bbc22b1c290dc618585b8841f0dc41bb820e8d5f0ad408e462785e60dc41b741038d5e040a1bfc38d07021ffa0fcc1a90bde07e2107c9c5041d03ce484862706fe03cc337855693bb226c12442a1853a0a82187cb45061d1d961c687650249058e09083e302c5276e264803a8f7720543dd425f84d6097c1c149d78b6e14924eac4c908011ef640587bc85431f5415040838106092a4e8c18b096d25764ae8126939b271412549cb859a3f024e4c2ad04b5271e2bd84450cef3ebc1668676937b06c44de47c582b61f140c649c5851e0a2c0924323845a0c8a226c89b09a904e609c844c909306040fc479d9092313c42547998f3a3ef23b2c0a70f31072e038806f0395138e70487651125059e4518166835f06bc116818709c51fee5c981330ff5025e048809706c926fe0c084c50969260e13d89828d4f10c435349bd835e04824c1c173070520262928c4109a9166e44286c90a49134e76e8b9b0b5e166c7798ef510123bac4c1853509a626ae71981c892df044c28f8d4291e725bc479853d120a2e6a4b8ca8f12e1261e29a898691e70d544d588f315ce2b2a479c96f0a7a2e6c482835513562444479477b8f0e1db43f041eb81b21dec0f548f3972a242c479473d8d8a1cf24ddc6bb0b2126e644d884e936f1a6c42649b18f9e07624d5c53312dd23ce4d588f3133e2e7a479c355173220544b78b95173e14f43568b9b0b5605d448288f2935714cc4b743ef98c20fba4d3cf010b6922466968b931a82224436d89a38aae12341b9455186e615442468556933b238445c481b90362b1a4cccb9b1dba11dc4094997881610b41ff499594aa1874163496f972e2e6440a88d892c317fc442870d12dd0de65cd8edf06f224ba439c21112c10e8619283a08d6f0a6435b449b8a1e05d42d3849a8b47134c001866e837b168c439415382a606f24c9c90f1595185e45088010c2d05260a48d588c7f18fc3f144a38162128a19dc6d5067526460cb841a92c703943ca49458a7e3baa104cf5304111e264a287f08c2f1e2442a861690a330ec428468589921e521abc68512c506ae6ac83571aad05a60d581688c4f3b7c5cd8ed30ab63b9c7648379121107ae4008627106907360e681ea931f2e6440588850b85263633f83928c2f214461d86168ecf1d9c449498b82ee136a39eca550c3a1cf22efca850bbd26260898480930f3bac4c2cf01119125e6798857892ef0e5c4b0c40d117d232e7d28fb11f8a10dc0a881cd119607aa408ca8710221db43c384da905f200441749299f4a3ec47e2843702a2054c0de88cb91de10741668fc0918b3b242ad48899c0238242a689288cb723a432d47119e823d522adc4431212232c23b8edf0ab50c067e08300887f202c386884486e738042a28557116e10fa142c80111b1083e107828506e51ace36087108d2f2d8c359458783d23ed41668fc30bb222221d0c3a10d2d12962528b9283cf161c0f34195832a079a2c5c5870b15078e0ca858a82a7054c0f141cd82a607322dac8c50b69252e4628f2a9193231479440e781ce23220e4ce4f0391231e6f388c68297052c5cc48c392962e623f9c91d1731016e626805a8c971fcc325446588ca2e72237c46f173116462c88b988bbf26742ef463d8d9218f234ec8c31729034e06780d2884f007400c84268beb113c0d4850f0d45147e4b08b9888bf117c2fa42a58b8e0a92209c51f082518463088b9c88a7114c34e46b18d622e5a32dc9a70cb519260388b910c912266035889892eb013409a81ff00c20222318cf3f0c6125ce52186d292e321b4565412b972604d40954099814202623c9c0e50f26149a3a2c69b0e890bbe17782ce9177086c0cd4887864222ea039c0a500e508165c988a30409027607680b901391c760d381a5024110fe38e843e90ef0c5420a8887182a21da45dc1a7117513962728fbc92df2284400887a92db38cc2a94969872e254a2a3cf311e7506d62a381b492cf24e462e89308c5329a42af410197260f9431481008cc7165433147a594aa2b843d2496588ba22e24b1ca110a41225619e854c8f4b22543d24353921e29a41a94659886e107432c44dd83ba2efc26e417d82fa231a3e1c7c3118d232e77f88ca92c31aec451859092bb064c26a495991421dda4abc17b0f6d08363b0820c8daf1b5c3e04955891a38ca4a9c40d0801248e57088950a5d227e2dc8f3f124519a60a98668894f103c0af41479ab2051c6ab430182a210740a984a703c60c040de458d89322f8c2494419913e149a152c51b0b1a10641528528929720040a54949910a16dc292414b8d9a160a0a4cd570292052a4a2c14d1009068620d81a08beb06942fa4943855a049a49fc91b122111be451846e927b07a47da471382d6048207ec0fd0e2523fe5cb8dc90ce615123c1cdb5172a2e5c6e4867311fd087e4658783043d24be7738908925b24445658ae7121524ae49580e50f2524ae0ab818e925322d41408e32924f15c42ac824c924b244c3cb49239eaa12843d787610d85248672681c88b23200444285268827171c2098590923b) (q (ReplayFast.packedGroup 6 0x8c411e8b2f16722cfc15d86a0898f3e7c44488931da2131c0f884a1119216f2263ce01091e0b6c227865d02ea0b347cf8b93049e092c14a880f11161734158806f00ce385447e854f1fea3ebc79885570a210f4e0ba8b9d1f96113c5cc88150fce211c0a281a90eee228c5c982eb10f20f1c03583d305fe10c421a87b30a2e1e4441f85b7098e092c34e829b101d0f5e1ea83d70be9219e5c9843100de00ea3d0cfcb089e2e6440a8777172e06a40198533032610944518b93083e2e7452e82eb0552241442986dd0fce0ee442382db028a0f1c02f806b00860f4c26487b310f21e843c882ff086a16dc28b883f098e136c0bb865d0d3a092c14d84c08dbb2e643bb8193083e1c34292829d110a05d42d382b30c17226412542a9973a0b8c24740759f9626b45cc852b102a26d44d98777172e06a401989e311462e4c42c889b114a267c63387b1150601d452e82a914ba2a0c7e58b99102a1ddc5cb81a90066064c29988a31726107c44d88a5065a0cc4199861b10a62bcc26481210d522cd4597860b017223f4270460b8da22822154c8bf0b9e2cbc59a87d280eb2a0c4f18fcb0a562e5c0d48b99102a26d44d98777032614cc4518b93083e216444d88a5135a267c5ce8c670f62055430d890515e6214c03a840d063e221c43985cd0b92173c59785ab166a1f6c1dc8bad0da20d2c0a78a09079e26c203acb99102a1ddc4828a830c362bcc0aa8add1136229463382f9123e03d434980750c162bcc03a8693055229844a38bad126a219c37c87030a45182e3c8851700ea1a4c5308947175a24d443386dd0dc6148a019cb9b065200ca17cc6c50c16187417c49e38a1e3f2a48fc9b513661dec15e403380662e6a42cc9b513663f2c29589ad133e2e7463387b1172a20f4287804a90a704f435881230b6e01c430541c7972e06a409089fd00ce071c18e483d81562e72025c0a51f962e5c29981a9173220543bb819311462e4c20f8a09009605ec54181371079012e7e58b970a6606a45cc88150eee064c4518b93083e282444d88a5179a2664025813d0d620e7409185b700e22e6c48f860a80972b747e585e70352012c52e840d02aa214c2068a5d1f96179c29985cf09f60f5c59782d3166a04844fe80670c560c644f148538d4611842318b2f13fa1a9c59a862b10a5012e7e585e7035222fc2e784fb165e0b4c59d8b35024227f413b804b0c562e6c3e9831890a70c645cd47d38c362bcc35442a38a5626cc4d6899f173a319c3d880ad173220544958fcb173a104443c82a30f2220245c98435085a135431b87d3038120f641e844f06620b4a0e0c193173a10447e58b970a6620542db870d172a107c212885302ee136c0ad8739038214a2429cfcb172e14cc20f842505321c22407c44f09820aca384cb9d08222e5c0ee8529973a3f2c3688a1b024a167c3e783dd8b9214a2151cb9d1732205449586370fa63f2c2088879172e14cc14e87770326228c5ca83dd172602b4368842d086a107c092859f02ea13743e785c90b4a0a8a368cb9d1f96109c5418a1b0da20ef231bcfcb0a021c2431b47d39f9613bc27686368a572e6440a8958812b1f4c04a84b689f32e7420880a30771131e5cd8fcb09b620a40bb876b056608e43f384c709f213cc2488abd05ca24dc295880e81eb08e448280e301e90bc6055824a85a70b4c1784727985624da2cfcb9d0b3e0f3c39347e392261f8a1fbcb9b1f960fdc429885904262af45798af90d5224d220bcb2f082e16ac42349d585b6124a4ddc9bb173109de21889d483eb01ac0218276804f07d4013818c83ab2e5414c81750d6e2fb40ea49db8f8a271e5f681ee90eb104443a4033972e064c451839d172610c40378033138e276a510c9ad143f1eec63586e0867b3fd419e4a1d8a8e3d5a50dc5ab0b322cba50bc193173220543bb4a1395ba2b22506ca1914422eb24c8c5511322155a4e3cb9b0a620bd41b144298852176c0bc848b1e390b7e4e3812485a30b44178425d824a0b7c12e41b5836a224a505c6e7042d272e47785dd139610723ffcf5306111cee405873a8ff70ab43fd475d81561d74127437b86f61ffa504cb970bde04940c08738940b062c156827683f312a424b417f82fe07e204dc0b90135200e5a185e51665108e40a895884a70a5412943db82ea0f6a17ecadd05f9057e211815e8e2f200c38b475d973a01ac3ae8a04940f38247118666940b01ac02783ba94070cb4487830c80d32e4c09084c900d200ea4e6c0cd0ef516762ce89cc94030b944ca4955933e2e7a0dac1cf0ae6374448a8e0b087a25540da49639f8610dc2bd49438822258a327c8a30c9d1ed64bf87b4817b2e4c05e894289bb13745ca40a181421a2a4ffc435085a1f3a4fec1210bce20ea4ccc44f078619720b1c45902c5217e42f85e28d1b3b244cc44cf8d1a133a10bc21717291cbe131872f024d1ece44285a701560a743d949f3972a0a740ba81d693db20545934353949226b41a946b78d6e2e520aac88f167605520afc51b02bd22de1cb87e882872e4c1e184c100c20aac0a1819a8b0f0ca431e4553933e2e7a19ecfaf0b0d06d60e785731ba22454240833d111238042a281b5116e154a1b4c015002e00641b449e7902e063a069c86d01a6048a4f2c6770889271e1e182f3097525ce0b984c50925142e4818972853f) (ReplayFast.packedGroup 6 0xcc56e8a83053a3f2c06482c517260bdc5ce879109aa25642db86c50326229444d8b97027a1dec0d480cb120a239c30d85331282107c0258a830c362bcc59d8b350fa62eb42838753017d012e59785cf0e4a012c06b862301ea24dc52e82af05ca17ec2f3404b972e14cc0d48129028a282428782e1118100ce4d989b500aa0a747e589ad172a03244cf87b118ce01d41628b9313d63d2479882f71eba2e7428780331f962e5428789b3136a26b4064899f0f62319c5ce8959107a012a019c79109aa25642db8193172e04f40d480cb08ee113c299841f006604dc2e685c9181a04b40838d2d00ce1b7c0e080c3090904de4d689b31f9603244ac8b9709aa064c162899f173a319c3c8870d0fce16dc5c9850f089e076c0d48533083e211c4338edd0f620aa4764813d0d8a17d419883330bce04dc696886f132e10d40e040bf8e9e04a202acb99033a26d44d98b991f9626b45ca80c900aa2a0c03a82f7133e2e7463387b112b209445cb81930352032c482861b06aa257c4a08853083e10943f1891f017e20f4052804b1412179c0e384eb05a502fe4cf8b9d18ce2a0c50d8fcb135a2e5c065861b06aa24140d48add136a1ec44d9815f09de13b427585150a260c34176893b01ea24d417281450c560eec50483cb017e27fc25b81df02b605aa0afc99f173a319c5418a1b057a3f2c4d68b970196186c1aa890503522b744da87b11366057c2078a5d080e103449a893b01ea18ac172814503ae07641dd8a0902ee07f410083cb017e136c5d589ff02b6173418184fd096d057e5ce8a8314363f2c5cb81a910f21b441de842d086a2824294806b0e72056c3d3815f0fc106765c988a304a105ae0bb87e082bf05dc12540c9902a2e6202ac0c900aa34b47e58b950a1e01d44f58f491e620bdc4d68f5d133e2e744da8c670f6226cc5cc895904a22e5c0c988a303522e4c0658477120a214c2278533006604b40ce86a31d920ca419883330bce3b7409b87e300e2129c083413780ea3f2c4d689b5173225645cb825111462e4c1668faf1f3e3d744f58f491e62267c78e8e3f039e1f0c2b980e71c1e38547108667124214d47758f0111923cfc7aa87af0ec23ed47e1800b0afe079c2d4830b0b7212842e9844f173a143c0ed8d431b92319c3d8817b0fce211c0a0883d017222c427088b511263b4477389091e4a3cec7a883091f4619dc222857b11fa3fd2096c1cf173225643e1857301ce383c70a8e210cce002c2bf8e3f1242079c7e58b970a66113c5ce850f03b60b347d782511146350c5c981a91b923e7c78e85c90b9e3fd4083807100de1f8c76e817b0b5e1f9c18588470b72050425088b10552174c45a8ec9112614d476881f11dce23244848f3f1e4a3d5479d87af1ea21cd2083cb9904a2228c0c98b97047e1f140fe888b056605dc0e189f30f2216dc38684da81972e6c194812c80672e6412888a317263f2c5cb81a903260bdc5ce844f0a6600cc12d818b120a019c3ac89d110a609ac13a83c3107a13842f387aa81932e547e580c903522e5c2118b9881932e540648fcb0f36032c27b85f5172e25645cc40cb972a1e6c04acb9911b202543bb40c99f9613d42808b99102a1ddc46c80958326228c39540559f962e54287807513f60bdc4d6899f173a26d463387b11366104431b8879012a3f2c28782f7065213f45cd88e701963f2c27e8b9d0a1e076c27f879b02be0c7c27b8329065a10b421a82a3173201545ce8fcb09fe057c194832d0a1e130c26080c902d611fc23e83d681932e6c01681dd024a07f40a28b970c7e041c1e94055856612dc25d816b02b609cc2f3819f1096028c0c988a10dbe2e5c06489ff09be0c7402a807107ed032e1518b931732228c417409587f617342e484fb09ea17dc0f080951f96143c0f08b9d082204dc026802d08fe11f43a480c30196086426f4137826e2e74208844b01860f0c00d80a9173220545ce8fcb0a1e147c46c8b930dba1c2209bc2eb01520f0a04ac2b302ee05ac04a804d0762028c090813700ba0af40bd8717172d0ec6087851f0cc102565ce8fcb0a1e0acc0b8816b02ee2e6440a86370822131c2888b99102a2e742088fcb0a1e02cc24c83b10fce025425d847b02b609cc5c9819f11421b72288c1250152017c08788850a3e23640e1879117261ce42db870d0ff1131e5ce82eb014602a40908125026e1d5c0bd87e6889711fc0b8847d0e92015c22541e1973a05d405685a705661b7c12580cb01862264026821903c111ee25b84bb02b609cc3a28b9887af13e42f343d38c9604a2151cb9d02ea02b42d382b3005a182c36f425184a22e62096c5370fa101d65ca89b3133e1ec463389ad136a2e642958b9710b2278c03a82a90f423f2c40a8777035200cc5ce8905025a2afc0bd861d12660b94247412d973220544da89b305461ddc4518d431a5a14ac5cb8dc9133e2e747e58075089e06a42998193084a2e4c20f89e318ce1f9c4238141116226b4019890510a61ec442c87a1039e1f0c78e8d2d039e15cc0738e0f1c16388c23d800b0afe38fc49081e708ee3b2429a85a906162e747e5844f173220543f388470c86007448281a90eee228c5c9889b114a064c7ae866f091e05d417282db09920f4c207840707ae2e4c02c8287007e203c21a812c87af131c1eb8b930076019c09080b909c2))) (q (ReplayFast.packedGroup 6 0x2e7a1b5c18706d508362a289a281f73e7c2de84a10c820832039c39900e502f65c98431017903e607c80fa8f0b2e5c0c9815b13b51e0645082508ef7117c32b476d862a25a239bc22b13051a7e116873687fb10042b783fc82f305e434f40bd972601bc05e40a18ede177a006c011001a23f4050475f865a241443a8b9a8eb705040a3848308351a7e7cf8fa30cfa10dc0a889cb02a50fae3c083eb0b891a1e0308130816b02d42484247848e1a7a291cb970a7a062c32a82ad00de271a205c99f16c62cc209cc40b016604e21bcc68710ae2844291421f86f2087c4844759972e1f3c0d487388b0b166421cc5cf08c2161208ec4390a720472025cb9d0842012a32acb9700de14f432a4757973218f444285248c5b2e744cf862c8b4b0bd43f544e7936a287a16cc01105b2139a1e5ca550f690d165ce80a506890d3e1a78b9e8237046c4dc82ba878b0f2c1e287ce87bb169414d840f07b9141618f85cf0a090b9e03782e6803706a400f801b002e14cc504475396c60afc593474f86aa14cc4884749933e1ef20c6c9c703191cfe05281208e6b0cb450943f78ec20fda2f8c16f0be10df61be837a8e6704d4026810e8e5f2d8c4db472b96ba1e2a394ca8307e91c9e5cd84310d450c16099875a81272e6c0658329086201bc04983048def281c49046838dee00f22fdc1a90ebd0d8e1b188a513b9126e172849a8b5322044478bac83bf077c03a44698d063d1a0cec2f3098606721cfcb9d073e17ea191c4690645165e2cb85a9112e3baa1bbce3706ee3882348c43101ca0fe2240c1cf0901197e1cb87168bc71a6c537873e83d722143448b5703d50d0e2e385cb1755046e4be897b02360d0c2f14197832e197c07141498292146429443f98cae03ac1fc41c797321a440be81c70f06044c6a188a3102e1dda348c8a1102e1dda139c47904e5038e11c80e30d2119565cb818b0e51121e32a84868e4b374448a47219c7e248238dca9108c22b220e3c22b1c7e2342068c0cd01a2035440e81c68e2f195c43a4163973a058c2f64709803a007c00c8593094d0ebe05883ae8e0f2e644518526827f388471b40df827e0f1c06f46dd828e2392368cb9b1dba11dc497452f913621ea1f2c88f0a5d0f261f283c88d672054597467b8b5622cc1dc43c9910a19ea003cf471e920f240038a0c8d472e6c17a87ee84e7056c13987448d4329045d641039726228c34d8102820b228c34d81048ca72e5c0c3853d031918062458652830b0614300420384062e5234bcf4707923d2226ccadb111e293459d84d88d0728347a4467b8d061c6a33cc42b01c10996547817b057a0992330c5ab0b260382177c1fb09bd0b5616a82ee83131da4016416d82da062232acc551269193648788a68bb31764494464792de1e0a31bcb990daa0dd21fbcfb50baa258a0d8cb970362019c1fb46299e4a1e244844167972629bc0b3461388a2130424b45eb872e17aa17dc2fb172d182e1148b928bef1ccc5cd45f184560e0a295ca830a55177e266800300e9166e4eb8b988b070604092449585c2130c24a4333866601022bdc5e50a572d0c07044e1813e02e427044ff86660cc427f85e68a53076c08345178b56164c3dd451195e62be432344ff830e13fa1f9c33307e5142e216840710f113fe0908459117913f62d58559165d13de5cd897f0ca907de5cb81a7055a019c0fb41838b6611440c144f5861225e47a944858b9e0ca4242416385b6058a277c817101611ea275cb63098d133e48c85de898f267c54188cc894f1144083c1250786041a24dc62b069624e224cc2e5133912161cb894288ff143c0ed447d8e4e24ea23dc2990cf5017602e812088c706a435141e583ca2e52225c825180225ca222c0e70e3e36d21c7cb9b13020e3a162c815058910ce115872080d301a45c941b5886606d221fc959173110be3c88b9881e703cc5cd41eb81e207aa212c99b0c51108e4d686968807055c3c943fb90161c1a08dc11b10bd0fde4e48b9687b71fec5c9415594b605521ebc99b0a15059e0b38b9287a7166c5cc41af88d206ba1abc35717390ec621f8b988743228c4174285850a2e621b6c355160903865978c671651026e070809a86c72144427431783261cba181c791173103ae19580ea845320245cc409984520262178cb3f12450bb623383a085a72684359407580ea3d1a167c5cf063e25da15bc019002a085a157c01f0036085a154cb9910162214404420d9f3e0832016c497005a0772151c42b165909f63fb8b9884f72a0c509402986da00a41b141f182ea07c210cca831151080633c84ce83e3147415b41e78be22e520f0c48b1e3a15e20efc14d099907665ce82e30689075e50a8a63062d071e3c2876d0c99070e5cc880b108907062d382db07b501a62188068833b12ec5f584b682ef22ac004416b865221d20b0c4570c25057e05283ba826f103c20387ce825b103c20384c0820f0b842c640c984f6068a061c1750b4e1f5440f40bf84fa0bc2043c44f024a0f0c170849a80eb3d24321816080ab17342178402805b00b4043404b973a0b8c2f6403380ea267c5ce89b50f6226cc01982f71f962e64025881502ae2e4c0c780ed03261f745cb80cb120a214c26485e708c60b6c167404b973220540ab858280672e6402a89ad172a01d44f589f9133e26d463387b11366) (q (ReplayFast.packedGroup 6 0x22f40a943d5895a1c3202fc10b173e017c24d8b95173e017c5ce83ef07aa295422b862d096d0f565cf805f0216126c5cf805f02162e5444d88a507a9126e5ce8885133e196c121859a87ab2e743d289050d122d144cf83d50f1e1bfa1eacb9d14aa18b449641998652066208cc0b90d4d03ee354849a81732e4c218865701da1dea04fc905114d017e02f844f152238fc5cf810b0c923d745ca867308ee3cc439887cb1b921f9c6e887fb032601c47e583f5095a0bc46da87830c8e2b5c56e8355023225ac4c48921031a3b7447a818b08a216bc3b3894511362d8c23480fa80bf22a436086c5172a2e7c3e5807101722d8c04f850f03521aec5c986c10d8a055c0c985330bea1ac420f83990e1a19843d1805f0a5102e64548e3f0d821b145cf810b0c923d745ca867308ee3cc439887cb1b921f9c6e887fb032601c47e5890505e21c3416584ad0c1e3e7c6da87830c8e3ebc1aa811912d6262449082cd031a3b7447a818b0b5e1d9c44d87a3128a11a478e89a7130a16e479f84a11eaa174c3d787611f6a3f0c21b8151117a073204fc80311620af202fc03b0172027c1ea805f062122f6477841d0cee3e8c1848f511e763c944848ee71da207c476448a9910a149207dc7491e3a0c2c7fa874901f63c744c2482985ca0b8c23e479d92121f0a3bdc037024d192636488a8861f2e744cf830e8bef02f43bd45838062160a1b6cb9b065217da1a3c1570a490b2e56e83e71591042e5cd8b9f11462e4c2188b63114a042c3e58193110a01c4105886703360c5c5ca853d117a06343c2879d03020c0c36286c10e1a1e8c32484fd173a0b2c58488cd0b9e12b41b68ad7068e2b244a4832d105209b401884a6919b1e84070882309b522ae455831c8217228c5c98b9f114a2e6c3e588cd02ae1b14360870d0c921e8c21882cb173a2c245018587095a2b24085836c919b221418148419072136a28bc39b0732084428b86071081140602b852880bf017c175425b8a02096a464c9bf05bd22ae2f784c910cd1db64a6896b11551abe218876c88472d0c21144218b6210d435743b9881a0c5434240a3973a108405183b8918f2514328485791ea1d9a1e2ced110ad0f065ce82e30b260f0402b83c4918323d444a47319a861cc46a048bd831614f40c648b982821e32358c5f50d62179a42bc7ab10ad22d671f8280916310ec299878491573bd476e898687832e74171859307810ee65ce82e30b260ee2224c1f508911a1e00c80171726086c07286868bc324042f048a9935a176244ccae707e90a4e5738292912f2b9c2878ac88fab151459946299eaa287432186288ca3261432887d485030a0442143f79e7e16f47aa84a10f5e0fda449ce01107922262d885ad1755220641288468d8f02b4363430f861e2e723dfc86d0f7d1e2e3e98e01140d09d6768878a84df09bc13a812690330a640ba850f09d306a427447738bce17d2333c819173917665248666896f143c45c44b383d23ed42ec408b8966307c25b40838116020a313c53d00de10c431345e191ae1782232ca5508c9145642687730f0a212a028cb9503521454028486f9f7a2ad47df45058a2a1412402c2bd143d1e36402878c90bf26cc3704859934e0d942da45a1972e107c0ff81930b421ce220cc6bb110210621e3cb9d0f9e04dc1e383bc8abb15642ae84728c23371c3084857930a1f541b2c8971dcd05760ae8c0b06c904ae5c984310255214e14c8b9490a32e744d4898c909f0d5457e8b97055a062c030818c8e4f05ec2ff40139736004c00886570e4d20fe5ca850f13e51f9640b8193031d073e0e78915118e1f94240418d831a2e5a1e2c3c50bdd17de5c9843117262e6c5cb88670bed20f644a88430ebe20be14087ee903310442f648099726350436d85488ff7245431781128ff31a3c317854e870b0d5429b8ace86ff169c3eb437b86f60e141c6437b86f60dfa3f7ce150d1d1fb624b8c0109251f7670e89aa8def202c2e7857a8227044c48a88c70fca2622308c7e71ba2231c6da898887df23845ab83ef0c2115f62be86f68d2b002c2a6857f0fa61fba341c6950d0507163f381c48fab3c0c46447c39e06252a2dacf030b69165e780894a8a7f14fc2cb47ab8a7e3bb229ac5350b2d1e2e29a8eec839338d40e4475f9c6a224a222c4451c191cd62228e0e81cf039c706454d81ce383a005c0e7001507960f2854c8a9f07942a7454b83ca382a0e7c1cf0a9515ce0e785728227044c2a5410382062e7a27fc1a909fd1b4e40c89cc8d27243c3af467b8a1e1fb22fdc3290e69150e2fd8b9685cf0b9c5cb4227968219ea0b6c22702d910ce228843286d706941b543799342150a039c0ed00e50b6634983788037006c5cb400f801e0b62068ca8b01a106161138184866703bc199463f920e18fa333c9030da5065671f84451c2a1e2c4b781950f86199a3c1c17d088a1f543ee87828c8f11140be87ab1c7e065449086470fa91dc64da87708def15fc37b47f7920a17fa3f7c92103291bde37b81948ccf199c49047e7822615ca3eec1130742350a3eace0f1c1622323e9ce15091a04fa3e2c1330152043a3dac2f502b91eae0058e0f0afd1e8615e86e08ccf383c71086668f372e643c9c8a313751e462228e01001638342bf478b9c2a002c2c0857f091a38047064641973a0e5c0254545933e) (ReplayFast.packedGroup 6 0x1d9c5cf87a91e3a2e74072843101d609a476483c50d2a14fc18585c109423b441668ff51f961b0c3b087af1eaa3d1c7a48a23143218a47738edf173e002440580f7089a19e2134c2e30a3a145c31a405f9e62010c0f58b951b6a3e7c7ae8e3f1a861f9c33986390a9a1f4c4908b9f0f523c7405187670d2a0b347d78b93173a2d8c4058ff50612113c299847f035209a41fb80330dc21eec5608b3900bd0c2671f86731a861f9c31c80a30ece15343e989210d2a2e7c5cd80090f523c744058ff50e623d1c7a480f71432113433c42698bbe01d430b88550b41095e45186bb0bc507de7e184371f46054433b866882e308ac2ca82568087010c5cf80f70de1028e05188f481ef20042cf8b9e815314f446440a393120a146e4409b8a1e179c23140438a3e010a033c3a90345010e0f58b9d072e019c5c98431008621dc349859308a214f45ca8709050a17bc204865f09f213cc17286ed0de6259c4998ae706ce14a41c4897480872e4c0728b9d026602a42e280430dbd019e3c980a3172a2e6c2e7880101ee2e4c5ce81eb0e1211442c98397173e1ddc0c985710e860fd457383670436019c02681d480cf0dac5c980e5173a104429485010152026c16d86df0242010c0338310826305c40fb84c513aa0482051c793173a10441cb888503d6028c5ca85f508060ffc281850f0e120a945c98997086a163c0ba84dc814722145ce81eb172a1c242288593072e104420180a30d02147c12c82691726068c343821b020e04c402b80670bf1028e3c98e15091a350c3f3800b0b022e742088b931e620e5c442840307fe10d43ef81eb101603dc7e58b95054a19cc1668faf173611dc4828edd1e3a3d747cf8b9f1b6a028c0898ec90a9a04fc2c582f10e8600244b085af0c1e3724185898911ea16943b68ed10d621b4479f8f250b82287479d84a10f5e174c3b08fb51f8610dc0a8815311de107433b8fa306123d4422684688bf30b6c2fc459f81ee1d0a0e2c1c5122907ae0f58b9f0b3d169633988f51c7e1d9a0f5c1eb10020f4a1acc35d06b210020f5c80103d62a1c542894888cf119c2d241eb83d61e4c5c941eb8dfa2e7c0f5852b173a0e5c43a832d15ba2b2237ec1eb17362b744828ac881470c6c5ce83970b26028c1e0871d0e2518e66da817d022622844dd8d4289ef035c4844409834a061c39c439b9d921022105c4f70c7107ae5cf81eb0b9e14aa0f5c1eb0ef62e520f5cb9f041607ac16ccb630e9107ae5cd890504162e545cf8b9b0a0a2b740f5420b8416147c5c9420b973e14ac5cf8b9d0822039416c839b063e1bf4196839715ba2e7437686f3041624ca1cdc8bf0fbe0e6c50f46fd910a0c0a16ccb9f1002108a0f5c1eb0d4a1bf416c411d8b620ad408e421d8f3221bc3a3821c8ef72e7c0b0852a80bf202c5cf8885068e2e6c48282f10f021ddc226805f06da084a27ecb9f0f522e745b1880b0a1e06a444285370652113c35e877b09fa025450b834710ce14a23bdc70d0a491d0e386877102f519e6482860f0cf1002645280088c6b0c544a945e38c6a1d0c2f1476d9c2a12343ee40f7910a1f8c08580f6848f091c5cd44f3910a0c0a123c21309e60bdc12344a78282051c253475585ca124a24ac4950249165e7648b9b1dba11dc4c344099da21b420f5c1eb08110db60c988a505760db21e4c6bb01ba0f221b2c59706ca1f0a39ac0cd019e230a1e5cd590eaa355a07eca55079603f21fbc53f0d620c2c1fb46b19dba2e6c4a286b080bb195c02e4731859a3e7c76e8b9b1f9614fc4a286b10616227a10fced31dce087a226c87d08991c4e5ce8b950a3a221c171831b09ba13e438940f19c56219471440d9803e00743c640d781ae03643f840e981d203c43f846f7802a005c3c646b188ee2612205c5e5081515ee40584e70af514ae405852a8d4f23d471f87668cc33b2446284430f85163e5ce87cf0b1e17bc05483cf07790dde2a683770e41191e2ab868c8a0b14cc23085048807200420140f781ee21ea316c4510bd5167e54186f08a0b06a428243cb879623542db44b7844a10ca24dcb45133e27a222bc07102b61f1c0f943ef912a0a021eacdd10ff50f2607483c884170b94363417f82fe04920b0c3290b9e0582085c80100bf017c5cf810b0b920f543e58193110a01c410582290a4a1b1436086f716c61d245ce8b950352143c1f781fd03fe14cc227888b0f0a1c34159898b0f410fbe299823e82170f541788b9f0a56042c4828fcb0c923d747fa84771e621f2c6e487310fce37443fd8735113622943d48b9d1e3a2e541f787d309361c3471f8647158e183c490846908ad126e442830288af0b347cf896b1dba16bc18585b909421b0c3b087af1eaa3cfc3b68ec90a3a0b8c24743ef972a22143e5819300e2062c0c68355095a1c3418143d580be173c0858885120a0f5456e83ee878f02ac2cf83c687830f045ce43ef8a4a2b2436286c107cd0f565cf88850a4a1b1436083d50f450f0620683c087ab042c4428b9f0a4a0f4c7ae8451114a226c3e58b950ce638fc7988dc90e621f9c6e887fb00e22e7478e83d5110a14940c9818b031a0d54256870c87ab0f546e482cd08ee2bcc4b58edd0fce1a542d7830b0e6a1f4c4908faf1f3e3f2c17884691b6a16e44c484a111ea174c3b38945130a3cfc7aa87af0ec23ed47e1843702a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc00980e9133e285c5cd8b93086201bc0ba853d10ce0f0c15c8097042a205423181bf0925061e04b858c81d3132450b818681bb380469681cf1c1238747648b9b068a24242a780e901b90ace38e805c80db0d340368b9d17322e541b984291736114c38e80a5034a05d4032853d172610c42648a170336049c0b68031004a00dc0ae84ab0952207c0dd82b286e72e5400a80190bde0dca214c8a304a10dce5cd853d047f019450b816d047d057e28c861280db2e6403688a304a102de051837280db285c5cd8b9308620d34037853d097a00ec5ca806d024a0604214406d973a169c5cd853d003e0bcc170810702ba01b405b839902bd12f65c98013173601bc29e84c9172a061e0c3842982da06321e6c3c3097a04920f7c1070bde060450b81ee84f31d2c3d6425384f2094a10bc81508dd037e2e084f701bd02867648edf173638042ed8f471e92190c1e68a23042e1e24050842881b3350476f8b9b1122036222cc29b0a36103c41943459dbe1d7c33a80f2839315cc70080e7140e04fc26681c4825f38046a181131c12385470e8d2d0ae6039c5038b93135607242b4854e800b38046a181131c1238745c98d2d025e210c3af80050cde051c2a741f19c0222542bf412f822638246968e1d10861d7c078834480731c8c097803f0072092a0d6cb9d05c610340f881ad08b1175607383dc8a530a740ee441b902a22843bb43739da2191477387af121223dc29441a18ab624240d0841b06e516fe6a185bf172506867648ed11dce06822e1c40d035907867d78f9f1e4e3cec20187af0c123f0c32c86771f461c640f087fe880b101c20245c186ca1702186c43109920c322e0c3f7084213e4300864483132e540ba81888343068446245bf8a2603620d0c9091172083206cce011a5a204c06c80e9029a1dbc0d0441b829a03a420d40dd8f12037420d41f7881218240fb41d1920a0b4c31f872681b3380440980d90dee1e3433781d08b4b261432880d90dee19bc421434d82da2e5a1a4c349069a1242294c5bd0e32128429441d1828207422d0cd2d1011167e70a85128b1f169c2fe458195ae2bd44c945139c0234b4240868f0a2515fe4d5882f0391102e5a0840a867b122c38c833c8adb23dc18043b5891e0ed440f45299f4614a22b4c3cb0db9144e4c880db0a25158e22785a7090215246d98141028e143c440454b82f61d4a1c4c6450f5e074c2bc85db1e761c6429f437d9f5e175c7d88fc50712054c4f2837c887f205421f453f9f4a1064166841c839b1c6449e82cd0399077e0a383cb03bd14a620c841d83d210721a2c41b0a9d0ac61a28815173102fe15880be868b237c5cb4333872e10ca0d6cb9d07320d1206fc3f71e3a13e42108f250c8a242437b81de817f03ec287842702d207040ba85a700e606b4090833313320e3405d80ab017e0a5406f880e8a2f20f44218549099b051c33742b7973611dc7cf8f3107ee15e425087ff08123e8c20c867d0cb23f042ee85db099a077c0788147056d028607880a08a2738042ab86dd041913e679883f71e76100c210445596c6267c596420b973629bc1054423928a13e2036c4550a7a181c32b806c87e7010c5cc43d990ae0e6a06bcedd1e62035c5cf43a7899a000c7a38643074e0f6206bced10d623b9c1fb83f309423c942e9890907521bdc06b815303be108a212c6b50849140e1be81528a03175c46543018c123f0c21b85bd0e3212847d181e91f620c02223c447039d13f67e5843689f311dc4d342b79d923cc45cf8edd0a9e10a42ab82b70d1a077c44144f38b2a19aa26ec19309a904ae5c980e50255119629e86aa8087202c02188850b850ae62f7884902490a8e15c82a288c72a4422886e0889b3cc41f9441d87521072223c62f0e4910f636b84470f810716089862f038907362eb81cc884718c41be43ef9dba2e6c23b85ae855f3b245038e091242165c1fb83f309423c942e986d107523b440a983ef06fa0adc157843700ea1f221f9c3f71e7612841f985d30f5e0ea4304841d82a63f0c20e442189421ebc2e98609039b0ea47e181cd083b10dc1be41e983d2175220cc1e91f6d10263b085d488073d047ab43f79e7e16fa1f9cf3f1ead002e005858087bb002c2bf43a99fea158a1c4cff50ad90df67fa856886f710245cb436b900e108a1b3c5cb08410a4e287829286131b1c5ce426f88ca2e72134c37d06f5099618a862681ab035436941eb80be10f20f2c419173105b63c08b9882c7017c0f240fb8a260f7207bc45502d9028e46386b080bf073c2a54043973e017c07b805f0086028c5cf40f78ba2202c39a870710560992051c80b01c220b4114405f80be010c4058b9f0f522d8c5ce80a31726039409580bd07b610c4037826f01522a4422a87e90e2d028e5cf80430f522e745b1880b014603dc45b40a380862e545c98b9f0f522e74208805f01f60fcc05140fb973e010c3d48b9d082203dc5cd8905173e00243d4880b01c2183c59f8b39089a0fd415d8ae70bda03ec0ea40a38132058a02fcb9f0086017c5b1880b0d36228c426880b104e208407085d10e0d017e5c9805f08623cc46a187e701ca2e7c02187a9173a3c740f58e3f172a19cc07586390a9a1f4c4908db501461d9c1348ec9078a3cfc27e81eb1f3e3d7471f8d430fce010c33986390a9a1f4c4908b930146) (q (ReplayFast.packedGroup 6 0xd615f82bd0401003e5ca8413001e147401a809b07821c74475409b8a3a2e7401a82e312c9025e0a1835e80db34b46a085a10ff100960368024806b2e7417185c2804b2e7c0028b99172a026c4cf8463012e00941a6800517262e645ca809b0cb6267c32489050a3a05d440a82d316c606fc248834906960ce42f9829d05360a5410383470d8a1c342a58ac707fa0d5421680348137163c5ce4097869a00145c98b95110e2e640d68505173e113c0d4899f0a3a205437084550e1a1104292834b107d02362068211080100d62ca836709821fb2016c44f006a173c21983a3013500160028b99114620543bb4005800a2e7a015c02b09bd00160028025011a196c4cf8a55172a2e64482881505a600245b18463005a027440a8b63037e196c169899f08c6002452a8175120a094444d8097016e2a3c3868b1b0b360f84447892701621b3c284878f125902de52a89050c1e1f541fa8b3d166e2b9c3018bad04920aec530850707e21bd44b3409d87da1cac2a586ad0e1a2cf405b8ae715ae180c430897b057616a4297402d805a3c6c7648d2d0ae638042ea80e7069a00145cc808d004a07446e48447140e162c7048faf091619247ae8b950ce63f2c6a18b93059a3e7c71f89211b6a14d4240830b107a3b441e28f310c8a1ebc180809d1e7502de48282f91595025e128889b0ae2205452a8905012e1c340bd83e1076a2b9c17c8292812f15c40ba89050c1e1f541fa8b3d166e2b9c3358bad02220ed425f814f052a0d0a016c025011a196c5cc82d3001220544cf890504a2226c05b8ec91a5a15cc70085d501ce0d340028b99011a00940e88dc9088e281c2c58b93172a38fc49085350ce638246da8481107a3b443d588591f5e267c231848b0c923d747e582cd1f3e0e5c04b802d0ab6198434685bd0942174c79881e0816f1cac2a586ad167a276415d8860811b3c745cc80250c923d741a68b950ce600147e58d4317260b347648f9f1a5a15cc70085d501ce02dc5cc808d173a3c7401286491eba00141a68b950ce63f2c1668ec91f3e34b42b98e010baa039c2b085c70b9615c471f816d03c637240be8db50902382450381f1107a14d476883c50616025c2ad8f251e620fdc79d84a108061ebc20480bf072e0c8c22885a70c923d740ba8fcb17260b347cf843108a613241f580d70a7a169c7a38697028616341d683590975035e7d78300817f1a342bc87ff1f46106433e843702a2054c33b88f0816f3ebc71f816d03c637240be8db51c12281c2408921107a14d476883c50616113404ec09d1e49025e2d3834d0ce6350c5c98e011a5a144c1068e150192129a046cf1d173200943248f5d000a0d345ca8673120a3f2c1668ec91f3e34b42b98e010baa039c004808d152211442ff860f1b9205f46da8faf0902382450383f503e2162c5708535061638fc128883d11360f1423485bd08423cc4322408d9e3a2e6401286491eba0d345ca8673000a3f2c6a18b93059a3b247cf8d2d0ae638042ea80e7011a3ebc7988db5039e3824503858b1c7e05b44908dc90a6a12041858097107a148c76883c51c2a1eac06f85130885027636888c50a46167a046cf1d173a2e6401286491eba00141a68b950ce63f2c6a18b93059a11dc7648f9f1a5a15cc70085d5072e0ccc3848e151c7e05b407481e31242372429a84470616382470e85171da20f146da85130ab63c9479883f71e76128420187af081200b476e868d0af20adc3ff80db07963e8c2d1841902f100b622c83230b4e05d408e8453061a132432b832b0c4208c4052846b080e02340af8888800b2e7c5cc834d004a00145ca850f089e2e4c016865b133e0b4c370854b0f762afc5008440805b06a4299844f0b2a06bc2e785f5013618341d1809d02da266450b841e800b2e7c7648d2d0ae638042ea834d173a2e545c98025173202fc70a80e90b1603ec287844f02ea044421385a7038206a478e8d431f3e19247ae8f31000a0a74294802d031236d44ff864302821b9c39187b3025e058c2a7896d007e14d476883c50b8a0c2c2de864501de38fc25087af11fa155c2ad8f251e761c647d1841906f900165ce8b9916c620540028397115e1fa4546859a800b0d345c98b99172a05d45ce8025017e001440a8346800b3c747648d2d0ae638042ea8e1501d2162c6da812f0a6a0c2c0d4850f0d3a113c2d3865d091e03ec3248f311eba2d8c25f81110a660b3423b8f9f0a162eac1b385cd086a0ffc0cc8e3f075a3b740028f47016e00cc4f6870d0605025e69685731c02175476481e301ce073c50389210a6a0c2c79880d7055e025a0c3c6bb114612920aec81d0a49049e082820a81bb03742a440f7885a1012079c89b06d903a66a18b931a5a15cc70080e7140e04fc0e481c501bb03c446940979c2a0012036c429173100de1e18187024900c676f8ec9000a3b447738d431c0234b407980dd0282153a012c031004900d60d280f6806310a45cc4025869a01b45ca8097173e2e6c29e8b99172601bc0ff8431002605d44cf80e9042a1c7450b8127033605b440a846316c600d401b8031004a06fc126815d037607e210acb9b0a7a08fa04bc34d00da2e545cf8b9b17322e4c218801300de05d429e899f01d2025c38e8a1710ce049c40a846316c60f0c01a8037037e125c0dd824c812f2e6c29e8b991726) (ReplayFast.packedGroup 6 0x22344d58ed1073621c442c8365172e2e6c07c8451031616cc2968faf05522e4c2e385cb0ade15641668f9f120a0bc47e58b9f0c923d74004812f1e3a013c7988f2501a23cec3d783011e8e3d241e8800715ae2b2a05dc09b173e04bc5ce40b781362e6405e84510b662e7c2f5812f1739016e01d8b9b08ee3b746968573172e3724223854d07ba3b2405e809b1732047471f81e30b5e19cc09b8b931b6a120447a888d124221c44d38d431f5e172c2ac856b173e016c1cb80f908be16cc7e586491eba04bc78e85971e62013c05b81db02622b9c3be813b12e102de1668f9f0bbe129c32281b5016d013e156818b06aa213c25c83c3017607d4502804f050604b41de413790162214114411d81362e645cf803b0b6618b402d40f9920a229a02dcb9b120a22145ce811d0d12295439e8545168a25fc07e80f908a2091c547805a817b00ec5cd89051f9634b42b98b971b92111c2a683dd1732026c5cf86491eba19cc40584771dba3b2470a87d30b1616bc0978b9d1e3a0c2c4538f9f0b260b3405e814d0c9e2e4c6a184a70a9223d43b68597013a128471f87671b6a0e6c2a88f250d1a034406d87af1f4607a420c867d086e05440a9867711e102f604d8b99172e2e7c01d8b9b120a229c1668f9f1dba11dc7648d2d0ae63724223854d07ba1f4c2c585af025e3c741858b9d1c2a3f2c3248f5d0ce6049c5c98d43017a172c2e38e3f124236d42cb8481013a23d4250876707363c9406887af081204dc34680db1f46106433e843702a2054c33b88f0817b026c01d8b99172e2e7c0938d4317262e6c48288a71f3e3b7423b8ec91a5a15cc6e484470a9a0f743e9858b0b5e04bc78e830b1c2a3f2c3248f5d0ce60b347988e3f124236d42cb8481013a23d4250876707363c940688f3b0f5e102405e41379b9211442c98b970ce615440a384a7026e0a2c0d1413782820522097c73d05a61e8a093cb6317362414178880b0792228c12b812702521cbc0eb8510823b2e7452a830e822316242d684388203221436287e3021606da02dc6ff00b627c4599403b8076026c5cc873d173e0b4c3d140e991b6126a05ecf9f1a5a3ebc0f083011026077c2a8403b80760ca45ce85cf01362e64405875680772e645cf809b00760a145cb403b8136202c4428b9d068e00ec4058b9505522e4c03780e880770aa45c9843100de137401d8b95020202f42fb845f0b26202c3ab856b08ce060c1598106820319cc5b18e15101622141a38b9d05522e4c218806f12ba098c26e803b1a86164c7cf8fcb1e3a3b2469685731c7e0a141e981951b923d747d784470a7a1c2422882cd0a9a1e2c28a818d03de248442a8181028e3cc429a85df0a920c2c47a87671da20f1432287af06023cec792855b0aa236d2074cadd110a149426a86c50d820b2c1f3886d095a0e143d387cd0f0903767148e2b0912065c43586a88197244c564409b804a2b7404d85cf01962e6c1fa80251505032e01280cb1505036e2dd84f48197026c2e7802501ba032c5cb40d39a5a15cc70085d51d92078c0738447140e248429a830b1c12120441e83c5013a3ebc79881108197009404d85cf01ba036c0658b95172601bc218853d06462e6400984c901d20cb44868913067e09b43cb80d281d3026c2e7802515ba2b2206ecb991426237c1c5892481b72b741fa40d38eee064c01d818d0b06066a065c09b0b9e009456e80cb159103462a384028197243448987f2813b3cc41fb409b973e027404d8b9b173a00945cc84cf15ba238452a82c7132a037416186e30e06149204dcb9f013600945ca8b99013a2e7452a88e11506055406e8b410a8a19fc1978a0f0196148c069890d122621b4161879f01a21ddc5b08223113a188c0c8896681a717ec56e8a130e3610cc44b885d0d79032e06e80b117261aec065890d12260b0c103866281972e4c35d8b9d0a8a29544708b41065e037433f8add0d4a187438186f508a2057406982f713ea27bc3f582fa813b0ccc04dc0251732026c04e40c5973a0b4c264806f08622954470832d121e21b44ef83a51022069c41d83570c561ae44b3409d973a20542758b9e8137026c0128add0e52009404d88a7172a00945cc809b013a2e4c4868913123902760b68b9706460e5c00984c904ce229a04dcb99102a0e5c0128add172a161423c8b9f01362e6c482809d172a2e6404d82b1035214cc1918b9f004a2e6c3248307072e16142d685b108f203ec40a859915ba031419885e7099202940f6850b049e098c50b87cf0eb20c740ad811f109621e4432886914ba03d2062cb950bea0ac204ecb93030e1aec34d8a6f04ae228c082863309a21bec07a409b88c22e7c1cb85850b5a16c407d85990a620ca40b68b97064606a404e80c50c9222fc04d813701d103165cb83290862032c0098741095e1a1406280da813b2e5c0d4858708f220545c9874506a609cc45181050e5e17a404d809d03fa0a2422b8255049e04040b780ab090504465c986db1a823b7c7648d2d01de036479285bb0af2100c10487ff0142074c25940ef9d923b447738e011a5a0682074c2ab05cd037e432866c81b7036c5cb409d813a2e5a06ecb9d0a8a09ba06dc53700de150c15a875881af03b40f640bf9a862e4c7008d2d0a2e20f406e8842816f1ebc1cd856c813b07fc03281f281370ca40dc83b70331))) (q (ReplayFast.packedGroup 6 0x1401880b70ae102ee56e82d311c21efc4988811076502de0028031045a08c402d8b9b0cae2e5c05b8013061902de5cb8b951b6a19cc00280310456016c0508fcb1b922e5c70a8e3f1eba009440b8b63098e3c74069405b804a028404f403b8cae18f402d8add172600ec451869b14de07943838b6516be203444786f905820c62050cb97000a00c42e78231045a1dcc5ca408789921a0a02dc30d05b60bb201dc90515ba2e4c0c388a30d3629bc38381050582038a018c16d1b6a00945cc8a1f133e3c740188e01056234b42b98dc9088e382471f8b950ce61204449839b1e4a039c50389210b2e00cc5cd84771dba175476481e30b5e21c44d380871eba001440b8a8315ba002448280bb085203847d78af31a862cd402d80dd035623fc323403182da3b2471f8d2d0ae638040738b971b92111c503892100763b7c43885d503c614d47048f5d173200945ca8673143e267c0198b9d1e3a0c2c05b85231c2a38742d2809d1b6a10a46a180310b7e3cc479280a0816f2e6400288171726228c3bb403b972e14f45cc8025000a205c5ca803b00de139c2f08a8315ba241405d80e10eee25ac4a787850fc611f455287e080772e5c5b188171726027c35d88a30d3629bc0d48167039609844a8895b020a081446e8add08f9001e05b8b26800b001c5cc8005007603b407a8b9e81db03b45cf40f5921e1b2452482f1101622144d68649147a2e6c5338a5f01de160430a889d054503b6002803b01ea2e6c07683b10fed03b65cc803b101622145cb80ed000e2e64002803b0742350c16c8f1d01ea2e6c004848d1a5a15cc5cb8dc9088e15341ee852b10160b347d789051f3e3d741788fcb1d9203843078b39172a36d40d5867303d61e0c4d5858b0a6a165c185844d1e4a0e6c71f81b481eb05b40038b99000a03bc01d40f390162e745a286890e7a1d244cf80e10dfe05ec38689f70c3103be5cb880b110a0e845c9843100de03b45cb83a1172a2d8c405888501c213741a3895d095a098c1aa818d02b609c4425819f1046042c3f1883710821e82076c70d151e2a343b881230fc6042c43d403b82da00ec5cd8005004a2b74394404f859a013a02dcf1d01b6016a01dcb9f000e2e6440a8b97000a00945418add0196217c27387a101c2245c1aa803b00de285c5ca818d02b62aa426d403b8fe62e4a002cb9900761b24076800510162112076c03b1732001c5108b9e81772a0c30d403b807602ec5cc80051016237a05dc0bb17362e5c5ca8b9901da001c01d8005173e0b645ce86bb02ae06a4287880b05e21c3448280e116720944079810b04262af4414848e81db00ec0028b991016221429240d58e1a035205dc03b1732001405d88a110161dda05dc0ed000e2e6401d800501762e745ca80f1012b055c1948b9701de06a42878b9f16c602f4037853710161c3427d8095142e01ec433841681e3221418140ef90161d5a076cb99007600145c980bd8d76221440588a30a4d02ee5cf899f16c61ef2043cb3b15d60f9201dc16d173e2e64003852b173e001c5cc8a1f133e3c7401d8b95172e19cc6968db5039e372424088f51c7e224c76485730a9a2234490859707ba162c29a830b01763ebc04340bb902a2e4c35d88a3031d021e00d8b970a663cc45cf8a1f133e3c741cd8f251e762e74019881503523d7402d8719012a190c043403b973e001c5cc852b017636d45ca85c90b9a3d7405e8b970352195470a801b1d9234b42b981cf0a9a0f743398dc9090223d4446858b1c7e248429a8b9f000e2e6450f899f1e3a0c2c7988893078a0fdc7688537006620540aa809500ea285c21487770c8a0b9c6a1889b114a1ebc0fe8513043a074c4628f251e761c647d7803a817b2e6440a8b930d76228c0c740bb800e2e645cf852b000e2e645ca80bb0d821b1435d8b931a5a15cc6da81cf0a9a2e5c3398dc9090223d44468e3f12422e7c2058b9d0b0e3c742cb8b9b1d920f742c58535061617842db80bd1c2a179406a8edd1a863d7407480ef0a263c9434680db1f5e016a06acb63006627b205ec13d173e102c5ce8b9700e61dca05dc0bd01763b747648d2d0ae636d40e7854d07ba2e545cb86731b92120447a888d0b162e6c23b85af1732001c06a40e9972a2e5c3398d2d1b6a073c6e4848111ea38fc44940d580362e5c2998b9f16c6205433981a91e623d742958a8313da13ac0f880331f5e3c7404a830b0b2e01d41fb86450f5e074c0e68f3b1e4a0e6c71f8892817b001c5cc8b9f01762e6c5c981670c762e4c34d88a3030e29bc56e84e7100a0b1406a82c101e902ee5ca8b97065217d202dcf1d07363c94068809d0f5e074c02d40a181a21ebc0e98d2d1e760cf478e838901b615e40ef80a10a7d02de6358b2c81370e54193405b859a00ea01ac0350245013e3d781d3007724f420e402d82521a2411080e8800f2e54003809b1732202c46f400780762e5c01680068077026c5cc800700762e7c405812f173a013c5c9864f024d013e1cb8111172e14cc0d485cf1736202c00d8367009e1c242fa84ff01da138404a8124809f2e7c32488850bc210bc0ab85b70a1610ec0ad80fb0eb1001e6968573172e3724223854d07ba19cc04d8b9900762e6c23b8edd1d9202f407c805b029a03c405b85591c7e078c2d780bb05522e4c6a184a70a9236d447a81eb036a) (q (ReplayFast.packedGroup 6 0x10fa011cb99102a2e540168025173e001418f8b97150603845a085ab01f614c4011840d17322d8c51087e900aa00bc2148b98805f2e4c13b826506f60f1c010402d972a2e64442880b173e00bc016858f000900be5ce899f0f6e1c34292402d973214ac5cf402790e601cc372402385ae026a010cb95172e006c028812480232e6c76e842280173c94467804e800b0014005822b00222e7c5cc8005004e00c440b8021173618fc48282f1076205dc01d80e104fa1fd44748b3908560aec53082c880432e640028027173e00c440b8b9702021ea478e802108c62a4415e87870ed6136a010c011173611dc76e8b99000a38fc7648d2d0ae62e5c6e484470a9a0f740f185af004e00845ca8673006236d424088f5111a248443889a7173e03cc2958fcb0c923d740a6802d0b2e2e4c6a1803d1e4a0e6c0da82450282051c0834021973200140118b970062002c5cf852b01e613b45ca8817110a00bc12d8b97047a09040e083e30042079a011c00b000a08ac011403b910a132c360864a804700c40088b9b004601a45cf803100761ea478e403b9f5e008c0168d43172634b42b98b971b92111c2a683dd17322e543398031173e14ac1668f9f00222e6c7e586491eba11dc76e8ec91c7e078c6da85af09020c2c47a888d1242165c04e84f908423c941cd8057036900b601883a11731008e0118005102e237a011cb970a66002c0c58b99006222140028817172a00bc0c685f500460cc41f14027800a002c115802d000a205c46f8026805b2e640088b9b120a2e7c0188885000a205c52a86890e7a267c32d8b45138a255c121870d01fa0de40164027972a2e5c33980271f963c7469685731b92111c2a683dd173e2e640088b9b0c923d74018800b000a3b2424682590742068c5c98d431b6a1d6c0f5805f111a162c26989ab0616165c01e8f25116a0e6a013cb95172e14cc0188b9f173214ac2278005102e002c442802f031600445cd80f3120a143c0d4847f031a009c03880410472084c55e8829091d002e5cf803100162e645ce812e8017001401d8571006200445cd8b9900b6002c482896080172e540368f9f0076164c5cb867300222e6c23b8ec90062123469685731c2a002c6e484470a9a1e2c2c5800506ee14d476e8871134e016c7e58b9f1732205c324812f1eba3c74166859700ee05343278b931a86129c2a486a707363c946da80870d1a0172043ce3f0aa101de008803b000a071c1cd80110062016c5cb8b9900760b340368f9f173e2e6c3248f5d08ee3b242468d2d0ae638540058dc9088e15343c5858b000a0ddc29a8edd10e2269c0978f1d0b2e02742508faf0ba63f2c79280d10f5e18247e186590cee3e8c7988f3b0e32177c11d81a280db00445cd805b120a229a02dc03b0b9e016c002881711bd016e5ca803b172e001430685f480772e7c0188b9901e605b45cf8b9900222e6c3248f5d0062123469685731c2a002c23b8edd1d922e5c6e484470a9a1e2c2c585af1c7e0b644908f1d0616165c03b8b9f173200c403686c50af63e7c06a80111a5a15cc5cb8dc9088e15343c58e3f12420b6478e8597173611dc76e8ec9091a3854005858b0b5e0c2c28f8d43172619247ae803b1e4a0e6c3b3856300b501de7e5803d172a36d4792867309020f62036cb9900622214181406987621fda02ecfaf1e3a027406880db09421ebc0fb405b91ea376c6ee820280af077c79886448083051424a4011806200445cc8b9f025d00460028011102e237a01ec52b1f3e00ea017c2ad0fb2116a008c011000a2e6401e8031173e03bc2b8402b805e00aa01dcfaf059a1132008c011000a205c46f4011972a016c5cc8031110a2e740028817002208d411986570c7a1492008c00500b600c43cd8b9900ba2e7402b801108a600ec2c8863d065623f201dc453172e01bc1cb8193008201e408c401180621e6c5cc8b9f00ba2e7402d8057000a00440c985910c7a0cac19288fc80232e5c29e806f102e063403b80b9061a004401d801280bb00c43cd8b9280b700c401e8b9901de2e7a02bc031000a205c1e94041972e2e4c0378193073a1c24455403d972a2e6401e8b9d0b9e161c0208161172d01060188b99110a001440b88a10a4d00f65cc841b172a2e6401880bd17262e7404a80f080632e7c00288e300622e645ca890f004a2b745cb8a49000a205c5108bf7045a08c401e8025173200c451086c90bb226bc02d85cf00622e640028025172a28845cb8231045a1dca01ecb9b0cae14f42378b93002610c403788fd09921c7402e833f04da00f43418a090c56121c03482fd070e0aac1728041182a0f7c02b4041845a004c2648b9b0a7a0d9c118865717ee01041cb80f70f2a103c0558bab079e0eea02dc90f15ba292449f82f9059500c601888e30009010611682311736195c56e8b9d00de004c38e80c5010e23f2018cb97000a00c4118822d1732009402d8b9b0cae14f405b8b9d14aa01b43e88013086201bc17988fd099209b45ca871d08ca010441d81250c56051405d406d9a5a15cc70085d51d9238fc0f18b971b92111c002803101ce281c3908535016e3c6c1858b9d0916016c76f8871173608ac70a8e091c3a16942de80a11f963d745c986db00da3ebc1a28b951b6a3c94339871101b21ebc2dd81d30e3224f42b8848b0a02176c7988578816f) (ReplayFast.packedGroup 6 0x20540428b9f135a026a03dc07b0779028600480a10b9e2e54051c043035e00343b9409b973e2e4c36a809a814305b45cb40998746026204fcb99102a22840c7405580aa002204ecb2508e1026e5c98105020502563648b9880432e640104093871a0a642f88764804320540108b9711421dda046c15b023502260df8998804300845cf408788220a6407280ad0e6623e43e285ef11f60492010c009010e2e4c0728815010a010c14c8089004200240438b93144212143248b9a804300845ce408982ea143c0df84e90c922e6c218806f00722662043c089102a228c3978085135a0024021829902ea143c0df84e9010e28841d781610cc6092c4878b9b0aee0a443a8833a810f010c14c850f02ea13a422786d5010e0a444f38382811319240048637173614dc5c9812b01ca024c03782ad07b605fa043c50f02ea02d432e408185fe2e7c34d822109ad01fe24f807f0495016602c8723093e01fe2d58817165901f63ed80b3044d01ee059830880f302144f64077810a1aca02ec815010a26940034005973200145cb88a1102a1dda024c815000a2e5c45086c9031d001629e8005102a012445086c9031d012600480ad172a0a640b7804900ee2e4c0378a1703190126021807d0b4e092a021c043001100162d3807700120fcc056800502ae2e4c2188815010a05cc429824b051a00241f98173172a0dfc5c9806f0a7a145418b8776800b01dc5c98431102a021400480e5000a21dc31a87b1116e001c2d38a910895001640a80771d92001402488a1031d0126012800907e602b45c9806f02e6169c040824b00fa01243f280b8809300241f9808100ba01e429e8738800b001400483f30ede38042088077172603942188f5d1a8620540a6808510ea0ff43d888b7173e3cc400385a715223e7c4df817312e60e9c12f83ab1c2a3c7401ec7e701ce0f7409f858b1c7e01c44908dc90a6a00f401984e2800b01dc5c9806f102a14dc1948005173e01dc5c98815010a01240044005800a21d41cc8395137a063c39688a100f5012616783290862039402488750ef2023445b800702ca2a4428640779146205403b85a7102a228c0048043015a021c040826b02e6092c146872f173d017603f805c810f02145cf869b0012010c05681811146205403b84c5096a2a4450d822902e6092c150828d109902165b18b9e80ef0a741534073803a007c00c85a7020d01c65cc88a1031d01b60738a07027e282c39240698726214438286e902b205ea02fcb9d05b6199a02ec0850495016e5ca850f0d6d015e2d38998801b1654006404380862e6202acb9900860a145cb404186e20102017c371130a00ba028c35b05bd00f61b883c5005f128432287af1f5e0b340174031930a0142016c79d005a00f40184051805a23b40688030809f230414087ef0ebd00f632280d1091600f2020c645006312843d7802f8c12102401780310a0500f678e88ec801300240088b92805b3cc4016403b842e2e62019c6110fce0f52018cfc309f900be7e583a8805b16d41fb402791ea2232012c29d0a49008e2d58aa70ea9006e48e8b98802310a45cc400f8a760d9a005c57d07dd0026005801b072e05b45cb8009172a002c002801b06460c4c00783b880130044004800500362e542c7816d172e2e644428807173e2d8c002800b001e006c4bb832106360cb41cb8a830e7626cc2cd82510e9e0d1c09e843b07d2008c3c288fd023e035a008c009173e0014005800f003600941588b9912ee0c8418d88fd0b322d8c196840d072e20540108b9506461d7401184c9004e029406b839f07d2093c131811f022e0b7419b83350bde0224148874f0a2900260048b9f00360dac002858f172900260128a8305622e6c48d800b000a2e6436484d9102a2e543bf8b9f135a00440048a650a0a28f408a86a080232cd45ad8b32801f003c5cd800b00360014008898f0386055c357401182da2e5c0078b9b00de006c0058005062615c42ac85c70b9610c418a826d041e2e541278323110e1cfa007c02d050a2e5c0058b9f005a004401780050ade172c007402f805a002c5cf801117322214002801b081a2d8c403856f15062d0c39d89b3129209443ba84db107220d405881d8805b002c01285cf013d008e372897680372e745cf801b004a2e64010c54515062d043a6401b973e2e74008cb9905a6221440087a3019a033c2cd400b805a00945cc8b9f00162e745a0899f0f75002e5cc843f005a0094002840d17322e7c5cb801100162e6c0098315172a2e5c0378a8316c6205451087e904ee069450b8652801700b40128b9900161ca45418b9f102a2a840704011972610a45cc400b805e00b401182b11dba001418f8d2d0ae63804073802517322e7c7d78dc9088e281c70480310076350c71f857d12420fbc01e818b036201cc3dc8b951b6a0144339801b02d218142408895017e01d410882d11e6200444a285b9004205041068ed3043e0d943228a1f14423d744cf80331e3a002a01ec023005a0ac469685731b92111c70080e71c7e15f4503892107de00ec6a180311dba00140128b99173e3ebc70a8a1f1442267c0198f5d1e3a0c2c5ca8db500a203a4339801b0146144c03a809d043e3c94068804f0e323cc479d403b97321aec40a88a3031d00c65c98b990d762e4c40a88a3031d008e011802f9732)))) (q (q (ReplayFast.packedGroup 6 0x1c14290403b973e021440a83ed151e26945968a33007610f434c89cf09ad00e604f8b97010a00dc00480591736017440a800507da2a445ca807300c100de02f8b9500b22e6c5ce80050012104440a8085008614f414c80ad0b4e2e7c04d8a21106210c4072806f15221ccc0ba803706a600e2010c0211729018640a8029031d017e04f8b9680b32e7c48d89ad14ca292451e40518012173c051402d805a0002018c031000101160228058809322cc03e403b810a09e200fc08513d900561698a5505f2048a009c009173220544958b98801f2e5c0218790801b2e5c0218e010889000e2d3870a8003003c0018001031608ac00485b3055a11240068a830b2a010c39b80991522004c4828b950532012426183c30ce2213c278804c80072e5c0068a9100062e740098b9515fa0a4c24c8b1b164624140048a5500d1003e5c9800d151e2a345cc86cd06e9000e0068a8f151a2e640018b930d9a0dd2001cb95001203940568411000200345418a91053205d4039873302e100062ca8001003a00540068a83151e2a345928009172a000c14c8175014e1c8c2ce824b007e0a1c0b68b97054a2e64495814b0b8a2e4c21a842d02be2eaa001c04302da2e5a000c001008605b45cb4001800615c411885670aee00345418a8f151a2c94548800100e200ec0048051172a0a641528b99003e012425f84c3078624ac0a58b93043601840078975132e0e3c26083910556031c060831080a305b45cb4049972a0d7c2c6808f01221c74338401f972a0a64262897303f60d7c04780ab0e3a1992001c00d15062c6c5918a910012000c4b982e5172a1a2c23d80af14aa2e72001c003172a00345488a8309862c6c591800900e61a2c2c68b9d05ca29540574003801a2c945cc80030e1a0092001c009003e049400180a1001200345478a8d16362c945918013120a2e645ca81750d1611ec43f80b10dfe052c5c9816d14aa0944367859b172e0424479881b111e018406f8b9f15e61e141b1401f973a11ec5ca400d88a2028400987f7172e241400680490142004c3fb8b97001a08ac00f404988da13cc2a0401f80862e5400480c90d96130c00f400d8142004c4828595001a130c3358ac8801b02840098595120a01445cc80a100261fdc5cb8043172a05d42ca8815010a002414c84c5003e029c3b4824b0aee159c035800d014a1b7a006c0a10026003457c835517321fdc5cb8043120a2e5440a8085064600241fa8ae715c20754485804705ca02ac112805f011e012452a84b1166e023442d40518cd62b2200fc009024a2264026400d814212b2000c451001a2e5c0218001003a006401d8b99102a002405482f3098614f42b0856501162e7c1398b93086211cc192832b01562e52006c0010142004c482845105d2130c335803b0142004c3fb8083172610c42288001003a007c00c80090aaa01442ae400180f600040048299172900065ca8065008616540ba808100ca024c02180a100120034075845d173220540098905014e14f405582f50002019c092814b009a2a3c456409380762e64451804300120034075845d02ea165440a80130d3e198c493822b0ace0fe45cf836106ba18940d94081972610c40378039172601bc01d84310086002400680eb08ba0a9429e80ab06460bd400783250d22019c1b78561024a0e0404b407b82da2e5a032cb99102a24ac004401380262e52014c19311462e4c21880e500de22ea009c07b001200345cc8065102a2e6c049800302da2e5c07583230a7a02ac32b822505ea004c02f8b9f00522e4c32780808127024c0b68b968127024c228807b001200345cd80eb064614f405582250cae0bd416a8b9900ca228c03d81750012165414c881500ce04943b48567096227845cf409380f62e6c0048b93012605b45cb409381d6004c055406580f62e6c004822b00ca2e4c0958431013a16545ca829902ea21fc36582a50126094c13f8451033a0f0c29c849d092609a409c409d972a2a0c01d800900ca2e4c0728b9b086201ec1158299013a2e742a28b4102ea17ec2ae83fd0946093204ec009045611ea032c0651732228c04e4065973605b45cb85b300f608ac004829d016615642b580b50166172c2e3829d00f605b45cb8b9b001201945ca8b9b0a7a08ac0758323001a21fc055865704d21ed205ac18b0a7a0a7c4c1801d079902ce0b68b9517362e5c00480eb064612da04ecb99102a1352041cb990ba2027203dc04302da2e5a038c0090dd605b45cb40499732021440a87d480772e6436480b70aea205c01d8b9d0b2a02840048071172e01245918b950c9a05d433d849103aa0b6c05d4049816e205c02a8071172e002401280b9045a159c2bb85750166243c01d8b9d015a165420880b506120bac03d88fd0ec60b9405e8009015a05340248083173619ac1df835f12fe08e417b834f068102f610d810f008e2e5205dc04711f902e605b822b013502de02a800900762e7423d8b94816b2e7400487fd05b60c22059c00900761902026cb95009a075201dcb990d9200ec5cd83d7173d00ee05b80b5016600ec5c984310a8a157c5cc881500e22e5c3518a65173d02de0048b99102a01c45cb80eb172902d602a8009173220540388b9701562e52059c009173201541958325102a01c45cb8b95015700341918120814b2d0454187d48137) (q (ReplayFast.packedGroup 5 0x2b4007801b0dbe0a640ba85a7172e010c125806b01863854700800d1b922e6400f80131eba0b347d7866705c210440258ec91f3e38fc78e802111462e4c6a187330fce00cc337812500da187c002892110862e6c76e800b10e219d423b803080272a345478012804300245cc84ef0eed007e5ce8009015a2e642778299004a2e5c00f80430185007e70a8b9d00122e642778021003e2e64451818e803f2e4c072801e804b2e644508776804338545cc81570d76007e5cb801b173a003c004866705c202b436f829902ea169c021824b00d638040068dc9173201e400f8f5d0822012c7648f9f1c7e3c745c98d430e661f9c019866f024a1394036861f000a24844218b9b1dba002c13a84770cea3ebc018401f9472008a00dcadd1506032c13d890d00122e74007869300362e4a007cb9d001e00243d8801f04322e6200fc47b102e021400340138db2008a007cb990f622e7400484ef173e3cc41ca839908223e7c009858f1d9200941088607027a01cc0158b9d004a08441cc8b990f622e7c303858f1d92169c0ba8e3f1f3e05343b784c5074e19ac0078297000a2e6a007c13d173a3cc478e8b97001a003c0c281e31c2a007c002813f151a2e6c76e892108ee16bc438802f1eba1b64010402b806e169c0ba8009053202b45cc886307c61afc015838c806f385400f8a8d0296002414c8b9d015a2e642778f1d1726350c39980750cde1c340b68023172e3d740218e01007900ae44287330c1500965ce87b100122e7c14c80ad072a0e642088013008e043c012816d172e00da012cb9900120a640ba8b9d0b4e009400481330e462e4c0218b9707f50096277802500562e4c38e86bb08e22e5a015cb9d0b4e05d40048299173200ac231870a806f069c1774025973a169c0ba8009026a118c3854023801200845ca802500462e72012c1750b4e01543eb402380422e54487805917361c540118a69173d008e5c9809f0a45008640a8009010a00dc4d28025165a16ac1f68a9100ba016404d80e5172a00e4010841500a614741b4830504b9008601b805d102a02144d28b2d0b562e540ba83ed1522008c24882e5173e00ec38a8b3d0e56008402f8ad7045e226c0c7402380722e7c01b8085102a0fb45478a8d001226943de8025165a16ac2128b9502ea026c0728059173610c454880610046130c10d806500c6066c0c9818e80cb0f0c23a80a70fca092c01f86ee80c32b9c5cf8037010a20544d28b2d00761c5459e872b0042017e521893b021a08bc44d818e807300dc0048815010a269402e8b2d0b56290c5ca817500762e7c01c83ed15220534262844b004619ac07f89330442) (ReplayFast.packedGroup 4 0x350c4c4816d1b9100367d78f1b059a19cc0218e01009e0f145cf848b1e620102002cb990036002404283ed151a2a3c5ca804d15ce006400b86eb0eee00a45cd8b9f120a00541494003972a2e6400d8009053202b420884ef010a0fb45468a8f0006052c49587331725000e00d8b95173200242778043015a0a640618085004a3e7c16681750dd63b241f6802100063854373800c800700745478a8d1522003c5738003029a00145cd890508fa00ac3868b98805708e4499861d006a2e7a007cb9517320024277801b008602b414c80c3010a0fb40108a911c2a169c23d86eb1d920b347cf8825108e003c00640259382274c596401d93862764596400d808638046da871f01ce0f7471f81e3027e248429a808507da004c7ae8faf02da05f430f884304ea00740068b9b1dba2e7c79884770cea00b2010ca91172a00242d3801b02ea06a4287805b157e2b1424882e514aa23e200dcb951732010c004829902ea2e7400580ad08f6169c02881a90a1e006c227805b00ae092c40b849100d6021417286df116e22bc5468abf158a23e4387859a803f010c053804500fe00fc2e2401b90320022007ce290dce08dc001400b80162e52006cb99001200140148250801700045ce8009173213bc00588a10eed002e5ce8009173213bc4958009173a))) (q (ReplayFast.packedGroup 3 0x1a002c00b15062d0403b400380022e6440a8b951732006c004829902ea02141f68a8d151e0014006814b1256000c0d4850f03ba2e7c0218009037a2e4c14c8175133e022403f828f13fe007a001c00900861bac7648e011b6a1c7c07383dd1c7e078c5ca8b99003602141f68a8d151e3e7c001814b1a86044c339800f004e248429a8f1b009e0f140098f5d1f5e0b345cf848b1e620102006c0050012029c1e1801b010a00341f68a91172a19742d58553165900365ca8e3f008638046da8b99003602141f68a8d151e052c6a18113001e00243758ec90e3e039c1ee81e3140e248429a80131eba000c7cf800c801f) (q (ReplayFast.packedGroup 2 0x1ec400081a9014a2a0c56e8b9d00161044024822705ca021c379870f0a4900360048b9917362e4c45186bb06a21c044068b9e800705b40018b96800b00240018b99102a0014042800d000e2e743d8816a801b2e6440a8085000625540034005812a0032000c0010009003600080228017000403b40078002) (ReplayFast.packedGroup 1 0x40b68b968003000c0038b99000200145c98010800f2e6c482816d172a000c5cb800d00122e6440a8085000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080840000020000080140020000000000000a0084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080840000020000080140020000000000000a0084000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080840000020000080140020000000000000a0084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 103, 157, 170, 172, 183, 205, 230, 235, 243, 250] 0x4080840000020000080140020000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
