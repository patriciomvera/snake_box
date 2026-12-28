import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10e1d1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10613f) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd159b244)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b234464889)) (.fork (leaf 0xce19431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239464869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11e88c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e638c698b3)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdf5b736c)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a31461845)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21c434865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2444688b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca19431825) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x120890)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe45c1380)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ea1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb5563234)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x1922a444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1da334658c5)) (.fork (leaf 0xe619c31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11f88e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c4f897)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12789e)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1021842e859) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11d80a)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19a2b44680d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdc5b1360)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcd593242)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10e1d9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe75c7250)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1742a84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469853)) (.fork (leaf 0xe21a433865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422744c821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x123816)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d63346588b)) (.fork (leaf 0xd619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021e42c839) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc3d802fe)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe05b9370)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe15c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x105139) (leaf 0x5)) (.fork (leaf 0x17627c4e89b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1a432845) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021f42e83d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcb58f240)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5250)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2d81f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11b806)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba35469855)) (.fork (leaf 0xf21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x20230440841)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4768d1)) (.fork (leaf 0x15626c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a32c4684d)) (.fork (leaf 0xea19431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x13e25c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc758730c)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da394568a5)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16625449883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x109159) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0x1021842c821) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x6704e)) (.fork (leaf 0x13a26c4681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc05792f0)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd219c32863)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e23c4580f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12681c)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e234466891)) (.fork (leaf 0xee19c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c861) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcf597242)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13e2644b893) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x129822)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844f821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1021e43a859) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x107151) (leaf 0xc357f23c)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1be35c69857)) (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc4087f)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdfdb836e)) (leaf 0x3703e0600b91682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023f460881)) (.fork (leaf 0x13e2744d893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1a432845) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xca58d240)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646a859)) (.fork (leaf 0xde19c2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1288a0)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1b22644b889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6565234)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e635c69853)) (.fork (leaf 0xe21a433829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1722d41c835)) (.fork (leaf 0x15629451883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4778d1)) (.fork (leaf 0x15623c45883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd5da4346)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1c61cc33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x18620c21803)) (.fork (leaf 0x17e2844f81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c4e89b)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe2dbe24e)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0x1021842e821) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5702e)) (.fork (leaf 0x17a2744d895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33857) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbf57723a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdcdb2362)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043e879) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xce595242)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1aa2744a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe7dc8250)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045c8b1)) (.fork (leaf 0xfa1742a81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16e27c4b817) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846f8d1)) (.fork (leaf 0xea1cc32855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227448821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15226444809) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd45a1246)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a2334658c5)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc4d82302)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2bc4f88f)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe0dba372)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa33462845)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x121812)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b23544c859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ba354668c5)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe6dc6250)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc778df)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8569236)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea35469855)) (.fork (leaf 0x1d21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1942a845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3446688d)) (.fork (leaf 0xca18c22825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4781f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc8589310)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a626c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe3dc037e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0xd619c32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x72064)) (.fork (leaf 0x17a2844e895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc157b2f4)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c63857)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc33863)) (.fork (leaf 0x1131a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc69873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdedb624c)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xea1941a825)) (.fork (leaf 0x1822844f891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122894)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc758e3)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844f821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0xce19431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239454869)) (.fork (leaf 0x106a0b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e638c69873)) (.fork (leaf 0x14224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdfdb824c)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc60881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb9d6c236)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea35462855)) (.fork (leaf 0xf21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1b434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc9d8c240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac5d8ab)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13a2644a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x128820)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18e31461883)) (.fork (leaf 0x10615d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc2a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb5d64234)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a433849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf61cc1d833)) (.fork (leaf 0x14e29451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4778e9)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd5da4246)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1be2fc5089f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee35c5b897)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x10d1c7)) (.fork (leaf 0x1021842e851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4f01e)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11d88a)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x105145) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdcdb224a)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233464851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f879) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xcdd94242)) (leaf 0x1ea2f45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023045e8b9)) (.fork (leaf 0xba1542681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10d1df)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x19224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x123896)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d63346584b)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63b47586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc4581300)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3345688d)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x85)) (.fork (leaf 0x1762744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea39462865)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61b435863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19a2744888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca19422825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcbd9031e)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646a859)) (.fork (leaf 0x108a0f) (leaf 0x1378be))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14685c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe65c5388)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2b84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b22644a889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb7d68236)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21e434867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda19426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4748d1)) (.fork (leaf 0x19626c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da374688cd)) (.fork (leaf 0x1ca1d432863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc7d8830e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2dc578a7)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a625449883) (leaf 0x1458da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe35bf37c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x6a054)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0xee19c2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c63897)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc32863)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x15e27c4780f) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12689c)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122814)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728e3)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e2644b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1298a2)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822844e899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da394668ad)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd2d9e33a)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xd619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x10e1e9)) (.fork (leaf 0x1021e434859) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc357f2fc)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43584d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17a2b44e88d)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe05b924c)) (leaf 0x1141b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023c460881)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33857) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1a432825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde13c1780f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x102a03) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcad8e240)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d432835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb6d66234)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d21c434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x16629451883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x19623c45883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1a432863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x13e26c4781f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc758723e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13625449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x102159) (leaf 0xe2dbe37a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x1021842c851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x5b036)) (.fork (leaf 0x1ba2744d88d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0xae12423843) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15e27c4788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdd5b324a)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043c871) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xced96242)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61ec39853) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x202304588a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13225c4a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846e8a1)) (.fork (leaf 0xea1cc32835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb4d62234)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635469853)) (.fork (leaf 0xd219c32829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd4da2246)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ba344668cb)) (.fork (leaf 0xd619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11f80e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba3544e895)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12781e)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca33462845)) (.fork (leaf 0x10aa13) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x87)) (.fork (leaf 0x17627c4d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x134838))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2b452825) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344668c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x121892)) (leaf 0x17a2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da394668c5)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe6dc638a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15a2444688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca19431845) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x120810)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac568ab)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe45c124e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d232462889)) (.fork (leaf 0xe619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x73066)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11e80c)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c440871)) (.fork (leaf 0x15229c52889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc59873)) (.fork (leaf 0x10d18f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdf5b724c)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc6e399873714990c3671e84911c7d065674981951d290c2e3b6876b02d50c265068a20860f03d40bf42fb85f628c2182ca310fba18a4322430395660fa2180c1c104850bf636c896e85f7191456a864285cb1fbc15242df8e062b7438042db828a05fa16cc8fb14750b5e41589df12590a5614a8a3a85ab1204551848285a728e41688aa1062d0b4618d8a38859f06542a542cd884628e2096c12d0d5e28f2165c27304950b263ee86e30b5e25fc38142b385ca0b7c0b142b18bee28ea157c1850eba1a8434d42ad827e11ea155c75d13ca271a153c1850d421b7c34d42a58352092a14ec18f14690a6e3f187e914990a6621f8508852f1924518429391a20a4a14ac12f115a0a4e46a817e85231934518428d952a1e12145ca3704062a0c0ff412f947622a409788ac85130c841938170850f3acc76141f383e63442142c1f31a1d0a0e0f98d0c850307cc685427f83e634220cdc19b185d09f60cd8c2c84f3066c6154277833630a2132c19b184d07160e28c2084c7071460f4261838a307212dc1c51835095e0e28c18839b07346024241839a300a11fc1cd180108f60e68bfe847707345fe423980162fd20efc1df174508de0ef8ba0846b077c5cf423383be2e72063c0c71705073e0e78b728463073c5b841d183a22d920dcc1d116c5067e5aa819f03722d1a117c19f168508b65178830845728cc04e82298852037a03dca39083a0f9c189807b044f0d6c0b142259472135c10dc2c5062507de39886a70e110196032816283eb038451941f39a0a000468341f190ea21e452641ef880a0fb20f5c18b146907a651980df005a038a0f3c923124a05aa0f2c709158e1c1a0f1cb7b16fa07762fa8a3a8143028451b41cd97f206145fd41c5982a305c0a1ca37028628fa0ddcc311866068e0b486db1469066e6118189184906665f28be3177229e45dd400b974e002c0e181df17be06645c98ba31766002c0ef80c717be06645f08bc717922ee45dd8baf1742078c5c8419997a22f3c5c48a751715002e0f281e703be2e940e18b9703ba2e1c0e78b79039a066c0d181bb038a06640058ec11d7e2c22005c00b162d06660cc8b24838b071459741bb83762cf20d1c1a31699066e0cd8b5c839b07345b541e7974e2eda0f2c1df0386031c5e58bcd17722eec5d38bb317462e540f1cb8316f629b45be419f833e2cc40c08b32833f067c59a41df9732061c5cd41c3818e07745c240c783be078c0e181b9033e2d5c5ac8b51168a2d1c5a08b35018e2cca0f1c1d116cd077e0e78b7483bb07740e881cd16d107760e78b7683a32d7c0018b60839f2db40c18b6e839b066c0e18b5a8337068c0cd8b4a834706ec0d18b3a837707140dd8b2c838b07140e68ebf1d7a2c1a0e6c00b162907160cc8b228387066c0dc8b488337068c0cd8b38834706ec0d18b2a837706ec0e18ebd1d762c120e1c00b162506ee0cc8b208373066c0cf8b368337068c0cd8b288347068c0dc8ebb1d722c0a0dcc00b1621068e0cc8b1e833f066c593819f03463adc75a8afe8347002c586419f83322c6a0cdc19b033e3ae475b8b00833f002c587419b963a06665168b18801728a4585400980122b14005419780122b0c005419580122b04005419180122afc005418d80122adc005400780122a640054005800a29740034189800a296c0034187800a29640034003800a295c00340018002295400141858002294c00141838002294400141818002293c001417f945e28ac5244171945a28a4523416b945628bc5224163945228b4521415d943e002a0adca1b0015056650c800a82af285400541559406002a0a9ca01001505464fe800a829f27ec005414d9336002a0a5c997001505264c9800a828f24440054145908a001a0a0c843000d04ce4208006826320fc003412f907a001a093c83b000d049641c80068243204c001411f8d9e001a08ec6cd000d046e365800682331b2400341178d8e001a08ac6c5000d044e34c800282031a5c00140ff8d2a000a07ac621000d037630d800681b7176c00140d98bb2000a06bc5d3000d03562e6800681a3172c00340c78b26000a062c0070b220012061c0070b1e0012060c0070b1a001205fc0070b16001205dc0070b12001205cc0070b0e001205bc0030b0a000205ac0030b060002059c0030b020002058c0030afe0002057c0030afa0002056c0030af60002055c0090af2002a054c0090aee002a053c0090aea002a052c0090ae6002a051c56f0011027e2b48008812710e4004408d886a0022045c2db0009022616c8004810f0b5c002408385960012040c29d000101fe14d800080f70a5c00040798516002203ac283001101ce0ac800480db0544002406b829e0012034c14d0009019e090800080cb047c000406382360002030c0bb0009017e05c800480bb02dc002405b816a001202cc0b10009015e057800480ab02b4002405381560012028c0a90009013e0318004809b0184002404180ba001201bc05b000900d602c80048063015c002402d80aa0012015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8f412d81f91a51096e1fe8d36847b0fec6a241f383e608f42178cf4847b101c6814233850a08cc2178cf28467101c6804231850608c42178cf08463101c67f422f850208bc2178cee845f101c67e41e383c609e40e88c0f04c1078e0dd8c38837306e413b825b047a30320dcc1bb186d028611980a103c608c40dc822f08110b3642582cd07cd0e461c88a3687a3371c6e483d1085912ee51d89df086d12de0c185e50bc112d60cb8a07142d121651f852f08490fc64b584e714710f7639a83f086ff060c31283dc86db28fc4c7837f09090c260c2836c80df060c04d806e835b060c0d64123830a058409d8122801300241844345868a28ca1beca310c560df2156ca3f13f20ab451b42a584a60a92148ca310c8e2b3c14840e5848a2a1412440e181c2039205ec187017912be3948a34895b1cbc51a447b88f628fa255c007102112a63968a34894f000440d44a5925e28f2067c0cf146112863228a308933190c51844978c8e28c224ac8af1475124e4558a3a853f000414f4487915a28ea241c0030ba910ee0c28122831b063421d4481830601ba069c0d31461032e0658a30819b0334518447f830200ba16ec00505b911e623e8a3e88ef121451f4475890628fa239c481147d057e0c4815e832306442764471830a1a6a0fec1fd146d07fe0ff8a3683f707ec51b428f800e0a3a100c201146d0c5618a8a3888df24cc51e446d926a28f2235c197142d0c7618e8a3886270c4c51c40df81be28ca232c1830bc1117e32f8a32847f00242b842358db225fc38341d1847e08d45f68bef17ca2f8c0cc845f046a2fb40cc8be317ca2fbc33a8bd117aa2efc5d381d088bf28c40798bcf17aa2efc5d381d0846b08d422f8465046a2e9c0e88bc1175208cc05081e3046206e4204822f167e29845a04465846a2eec5df8ba703a1117e5dc8bbf174e0742177c2ef05ee058a22eca3f0a7628fc09f81c488b710141f54349946216bc1a4445998c21ce463142d785ae28f2071c0e31465115e47188e9149911564b58af312c510262048b5286f70dec744445386f63a1a11ac23517b5078e0f18b7e814302845c6445185c228e2225ca37013a09ec0c74449947620ac47e88a8888f398c73284e7147d11160ea8a7d03b110e627084d1149510de51d8405086b20ac45843299aee0ca46bc44339b8e235c6e44431800a05c2217cceb04e233a2216c8e5149910ae26d8a3e884b0b142424193832628d220cc3ed154e0f9a209ca3905c2108c1dc441191a6233c526440f946e027429d818e881b21242d3886288171b7c372816a84e309c451b43b791ae28ea18cc319147108e637986f502d5073623f8a3e838b13941db41c3830216720cdc6ef0dd205aa033c06700fe058a073ca3303ea29cc07340c79aee0ce46bc400b881610340cd81c5039e304c0e6800b174e031c5d7823903322f0a005c2390332070c5e38bdd00162fda206c1bb1879102e61f8c4c848306ec61d41cf8482102c11a8bdd039e070c5e4440b97e608d45ec8bcf17a22fc45f28a7b17c508d60e78bc5174e07460cf8baa839f067c0638bb0833f08d4205840d039e0744204819e881b078c5c0440b81422e3a204ca39081610245198b510b762d3a205ca3516a2012c5a74409969e01245a8440799ee001c67c43fd9a62001469943fb947234fc17a8d40869f37dc1a78df887f339644c08e5a846f3a8c0cb8ea483bf3aac0048eac8387031c5da81df0142070c5c940c7846e0fe40f180c687f302845c841e396f6078c518808516f907e66928a3f058e348a0c7c1f9146d02865c480a11715062e5f18be50d1a1a240bf4069946a062c034818e87e316a438543e391f223cc52642a380020b9c15143e1940e25f44b242a385460a7a1eec88d0bd217821edce3d092e38fa1ecc0d702fd0f5e51d83d515ee22ba1eac8a714750e4e51b853b07260f4e51b8391012a05c21c9ca3702720e4a1e8cdc71b9223ac51d422786ae089a101c203146d0f3e4b28ae112d90f364f18a3c87971ff432f43b994720a240b8803d05a50ede162847a876b246448d816a876728e421483b180860c4a1d4c66f02fd0e9e21183ea874315841f5439f827a07e20d6c1ad00dd0e76246848f02e10e6e439887d02fd0e6651d88ad15e222ba1cbc8a914750e564968a3c87270824100439183f207fc035838d841605c21c5c293074a0e1647388ed02fd0e0e4bb884712c90e063928a3486ff0b1451c4049809228e21bec5e90c890dee7418e8513ce28ea1bbc4d706ed0de63968acd0e550dc6423892312c90c5e18b8a388083319c63d4027995e083c658402386e20104013802305a628fa1bbc2c5063d03960728a3286eb22c451d437381b204040b54371883a28e21b7c51703ad0db6351869a86d7276452643699cda064473742e58fba1fbc172836795220912180c26b06010d960738a3286c705fc41288b081c328cc53880e086c31b644b4435f9b3636ba1aace03031a38121a8ce8f06a10d4e519827301c10d1e1ac83e6868b18d431e8347068906560ca8e9886a3065474b434f885628e21a6c131028221821a5c247151a090a1a4ca310fba18a43234347959a199a1a1c7dd06850d1631a863d0cc90d0e37183418e0a045c381433f8dc628444b5433d883a28e219dc6250bc10cde08e81190e010cce4b48afd12cd)) (q (ReplayFast.packedGroup 6 0x38ca301c7e70e051806136824884af028422381bb0082095c22c8c508bff0c8c1928a4a8bfb0a2415d831c8bf701f410581d88bf30ca46b585f79a9a35522facd811b060ca46a684088bcb25fc2bd449f893e28fa2f1c40106070c0c1f545e192ee25b22edca3d13be208c1ca400b888e30fc2ed800a8bbf383c4938e10888f301c0968c08846f111c51c40a1814216c411b45878b0e28ea2eec9031461176e0e881ce8aab155451d40a3947e11ec0e680a30aed176626b84be8baf16dc29945d5947e0b142e9c4d708f5008e01c802308fd07160e28a3e8ba3250c4a0817e8b9f2f940798be28b9b0b1420e83ac8b03160451d45cb8e6a08d636c82348b932b3c1ba45c782ce1716139834a8b87261c35682de896b25ec25a412790ca049c43145c1946a011451a84e5027e05940f5408f8db207da038c08f00e116fe17885bd883a0f9a158c2b110d50cbe19781708b7314c428441f78e621a9c0fb8acb0e1515f6135857c8b671cc40bf41a598c2069463141b9947e04dc24782d4833f1f8c3c24199833e06640dc42eb8b6216bc06542e785d60b9c2c445a19aaa35aa2cfcc610e8e318a01bc0cf006e032a2cecdc70792372223aca3f039a2a8423a459b8af21c1a2cccc610e86318a2c7c9230b1d0e166e383851b91165e08481708b2b25fc4b240dd86ea03741cb4593947a245c2c8c82b12ee04622c7c81d094d149e51f85270916073212cc25912fe07da2c6c2f305da058a2c5c1bd037e058a2c4c1b10366058a29fc53f147d14566f585151bd9161e689882d1a2915de24585768b0b20ac49b4583947a245c4bb86ab05ad1606412886b02660dd2158cacb10d1043615885f30195041e5f28be3020e04340b8447188e205aa2bfca3304e6037a240cdbf1ba501c603884808afb059c12140d18e060344384457b8816259211ac2350af32b5c38245778912292a1f6c3ed15520fa22bacc8d194515c62d685708ae725fc432457192fe15be4328aed10cd15b60d187068ad717c445945698b4e05aa2b3c5e708c904661ca811908d9157e2d6886501ae1c122adc9771056035643180d510d50d8e51d8295052617c41b14555852605fc41284948aa728ec41589ed072d15362d7898710c5152e51888fb0b5e28c42f987e709411496128825f04910f3629283cc8a9328dc29d813f0895151e519826d01bd14e651d89ed0891070e0b58539038515163ec86d50fa504460b6816f044d043e088810f1495150e2d281c2826b28dc10481350a3514e637586e702d514ce2d381c28a47110c220816280ef0d6c03b4521946e082c04a81fc852f28c42f7866d052d04c62378131072912de2fc84b68a3f27844e341dd83ba28c228dca37040229dc10141ad8dc625e44b74077813601dc0d6451993be245c4e3451591fa28ea289c91f124205aa288cdd51b7636746d3450d947e122c2938476899728fc29d813d08f5130e6d18dbc8983368c6db442f9afa364a216c1f91acd10266a88d66880f35446b643fb880e0fea1feccb519910fe665a8cce84cb099464f437b9912327a1b4cc891949095e12b8c7a84ff310c62d402f805e315211ecc4318a908be117842f1afd08be0fc83fd1ad107e60fc822f047a09fc68d41f983f2354a117c33b045e132c670433b8566130c66542b38566130465b42b384ca10b4650426584ca1024645426584ae0fe463e42578376099463441bb805e095c62b402f847606ec622400f801e00340c08043056600ba0c1c8930bce060c3af86070675065e3f4819711f226244f58a16850f284c478427d942622020cfc19f04f906e60cf8bd503720da45f5423b833e08ec1438bd6850b0a141bd44cf899e0dea283ce391c95141671d8e488a0738e472445019c3238aa27fce191c5113f66f3828089f337146ec44f59b863762278cdc51bad13be6e18dd689db366c6d844eb9ae63622274cd751b15138e13b8d5c83e733540f944dd99ae07ca26dccad198513566418c948017002c639427d97aa08ea0cfc27d033e2eb213ecba91781077e74e81de84c73a6c0ef42419d3a3a820f1ce9b1d41073e0e78c5c8017073c0058c5e83a3078c62341cf89aa090413e826303a2073c60844d583c6312a269c1e31891077e74f81de832b3a440ca437b9cfe0dea229ce7b08a50a1672b8284899f395414242839ca60a0a1aace5105050a066fa828084f337cc13c434f9be20d541a78dfc86ab0d54704442f9aca0ff60fc8d4e84ef348413b42619a3e098212dcd1d04b50fee68c823c83f309fc1fd83fd1a2e07e469343fd87fa34d21fdc3fb1a8507ce67381f284673394119423199c608c2203ccdf045d09fe265827f080e33742178cec880f101c67d44cb998e130e65984c1993a10b6643840998f20fe6632826598a6095e0dd8c4084772fa40dc41bb86d206ec132825718162f9c11d41bb837630d21b4cbd3050f2ea45de40a19682028211bcb3f0141077e14381df046e3aa20efc1df1d610a1e1438369046e3a9a1b4c1df1d5d0a161428e6b07f23982142c3691ce90a0e1418e6907f2397a141c3691ce50a06140834f1c010a061aa8e0c84f309e41a78dfe84f30d54705427784ee09e40fc8d2e84f30ff469e427787f6352a130c26104ee07e4696427787fa34ea130c3fb1a91096e12d826103f234aa130c3fd1a71096e1fd8d46847b) (ReplayFast.packedGroup 6 0x1afe2b0857c853b187c51d41bb974e28cc5e786110375080e1c6820284772e9c11d829c8d7b182c6b746bb908e21240b546b982c6026c1d146b7947a25dc2364219851208642ff423b847606643088bd08d6b021424945c987ee0faa271c3c311ce138a2a2c53b0a8913ee162853b0b9113de1188cb91999091627d84f7048901ce03981708d631ac44e246b3947617cc35942318b0e08c20fcc58703f108ce2c3823289bb161c26e41f38b0e07ca216c587085908be2c3822e8d6728ec4f283968d632b9c4e741bd873e06f451b44e389c605c2357c6ed0ffa12ba15bc2b7053d1aae135824285eb027417a4057875a015c1d1469f8a5e14f44e6457f9466011c2bf469d886636ca073ca33008e039a284c50f0a5e0d640da85088bbf177c24f81708c0b31843a78c62895b03443028708818f35dc6bc80c7065d10ae25684a9009210ac189469b8e162b2c3844555817e030c2aa46998faa1f7c5264295852a28ea34bc00502fd19263ad84fc83ff28dc13681ff00d6063a104ca3f0ba6135c036c06d08ed075e10481d688bf181c22f42958c920a5233aca3b11a219d22e9c5d3147d1a563988706872302441c84693841a081c525430182d20c02348c09101c507f651b8209027207f230cc4d70c311a3e3ae875f02d51a366bb839b1af11a2e51c84e5008e0c4a2c3ccdb04ba33620e7c587039e1a0462c41cf839e31ba340cc6118c631445448c4e8a87363c1ae8d8c89cf139c51f45138c5a150a238c51308e119ee33d868102fd1a260d5844f08751a1e48b8a3c8d0b100c1fb8a4a817b18bc318816a80bb28e402384230625016609e81cc80a3016402e8051017919fe4b68adf12c507a6519841f03d1071651f81c509ca0b141b3cab908f1091e1b382468cfb18a43e946799b9e37442198db3098119de129824480971cc435487088093012c0248a328ceb20a4269464f84a609122bdc9790af5136e26d8ca71935191651e89e1072900460088015044e0afc20e83a28a0318bc31881e6824704a409144ff86ae188a140c2810a01096e14084fe846308c412d4587839e31c2280c6450a010d3e3228e2684ef0d3c6e58de084c309842c382771abd191e1308d5a8c1709846ac434f869e191a13ccde504f1139e2738a3884bb09743f78a30876b277c30540b5816a0ed231fc2530b120922304c609147918ee314863e8013263400440798aca01e229fca370a7e18ea2ddca3f14720b14273847a8b1f211c2c74487909216ea161ce3d1c7e0f6c32741bf890e28ea037c1bf06b601ba151c44106ae0b0c151447d947e020c044847c84ff0fec13f466d883a0b141d545b98b7228da093c97f024d19ae415897710c519a651e89df0261199e4f289ca8ccb1d6c4e34663905627b445946619bc609e2155c9250555093e12a824f149518d648b89df139d168e2d185148b7716dc31a45b984da0a2a2a6c1c10b71111e415854c86cb111c27f404b809616ec51a40e39466038c532836480a3014402a81d48cbf373c32ec6471bbe0d3a0d3cc61034e318a1a9ca33008e0d4a02ec05b00c2075202cc05900ba07521c8c01f002e28dc13683908b671cd42d94605823a05fa07bc01f003a2f945f1810701ee28c43088a32894f18141aa446b93d211aa1dac3b51046129a079c0f30d1228c232dca3f091e04e423a42f5946609b4071410b85ea28e2082c577020a042c1ce4657810e05c232acca31971180e2d78602853b28c45dd829c805b00b40664009901200221c6c2090719194e51e86a9072910464c5898d08210c6651c8319153e0c5a328ca3704da0834295809d03fd193e24d8a4a873f28dc29d839e8c4b32bc3128cb08c9b0f1c167464b8c8a3892324c5ef02fd177e24e8a3e8b9f208c0b544a5894a28f2250c03d01c107763ed85f30941021604281dc894b129456c846c83fb28dc1008a7103f904ce13d81ea80a707d402980de81ab21ac06a813302fd17262148545813a0e8a1d4c66d0751022e04581708a2b1ab44bc870289fb1ff42a2404b809628e214ec1990476173c5e740798aba146203ac07900ea0a72271c18902fd134e51d85c90925111e28a84fc869f14541a743fb888e134a0fcc58707f502862238587014207e46b6425b8b0e096a130c58704c113562c384e283a3111c0e841cf888e073a216c0a1088e161c2164265888e0284132422f8142111c2c3822f1b2500be0508447005d0cee22380a106750ace0508447056633220ddc447014206ea11dc447014208ea0ccc44701420662267c00b09a908de11b84ce850b08dc1424283846e0a0a1aac23706a914062ef850089ff177c27f42798a2a09e2140c5151bd20a02323c5df1c2919162ef8e168c8720b451d462b8c5618b40f3443b827a10ea320c163044e0b0c1d1463f8fb6188231ec16102ca058a31dca3f027e080231cca3b02d6187c40e83968c6b189c37785428c6705b40b781628c37009c65e43dd87ba16a439a861a8c4b1f0c3e0817e8c4710741f346218ffa1bb43e942c7858e28fa243c49315da121a30fc88b111a05aa30ec70b0c372b6438243c5877a0f14525461987e228fa30bc5651422039230ac53b146d184e12980e48c232f9433a8be283f728dc29d813f03f5183e09686ad03b1183651a87fd0959182e289816b104624da304c5130bb605aa302ce471c5e))) (q (q (ReplayFast.packedGroup 6 0x2614235421786420c9c10b477585760c8418f40458ac201123b9c2bb08f108761c683310d25011610e8a3f089e011210ec45d146d085e10e821685730ae418e46918b661c12223c7350e0d0d8e4f28362875323ec2234341946218a43ee8341075119f615d81708ccf034408943a994621f741d44655930e1ab416b4045883a16f41138045044901461c6805102e117fe3ee867c8a5b28f44c386a312420b5a13dc27b146d06760ce817088d31d6c333439791f61dca108c2110bfd00fe0b88289007e0c7a110c46908ed0876110821d02e10636078818c80a301f4028438990c2035c3834373872a0dcc1cb4387870e0e2418944278a5a109a1e9cc8d0caa08c2075ca3301d61a4209bca3f026e123c23a431987a600fc19383188ee716bc4bf86bb10c518b61ae85bc8b5732e41194497946216ac337849683bb28c431681dc8edf08ec3b747719b0a13b23b7c27f0e7d1da6415886287a320ac43642bf85da0afa1e3cdc9078e0f423b3c0c7030e1a323b2c3f70aed1d8e3b182948e8f28e46b183290e8d1d8e41284d28ddf25b419986ef03cd19de2c4867683bf23ec3594195832a077a1c5c38b037d17264f680dd8be2172206ac0dd01aa0dd213ccdcf04f11d8613282788bdf191c6b7456b91aa15aa003c0071499098e2f788d51165078e0f182628bd317a41cb41dd946223ec2d281dc8eb3066411e46f99b0a1bf2087cbe5021e2f8a10ccd4d0431034e06980cd010a14e22dacdc11ba5086620386ff1ac6102210bc219042e17fa26ec0c101720a521a3c41d068d12be2da84ae8247110c0d8812284c3137413041f383e6098226ac4dd09a909060f984d4832b065412041e3832a078a276c6f909d91d3637c8dac8dfb1be46d541cf839e1bf2119ccd304651bee63686fa8a7b14f451f47498e9228fa2d4ca110b511c863a68a3a8e071c0c51d4291852228c2357c7211475155606285548a1310fc28446798d5e28d205ac0b10169154e2a98a3a85ab0b5451f458f9116163a116c2c70459099633c8a3a83f309940fc44a1946603b42504757825a114a15ac2b5053d11ae47f846a85670acc0fc43f999720fe23aac8f514991bce3df817e83bb07745184453947a25dc415839487fb21a45798860862336a46ce84c2861f217c42c833281bf0c3c18880de808301041b443a785c20e9a132c265004e0ff21e8c4530de60f4237fcd830dfd1d4e17085bc84cf15741334751873a11d23a7c0f5116503f65f280fd17c519ee5f28be30cf6041a3a6c5f111da06fa3a5ca110cc90cf6085833c81c303840fc4625825a0e52217c42f146510c620f83ee842b09ec06f4213995e32c43128215042610c21f9c34f1c69099e20e82e107e5038639583fc814728dc29d8a3303fa027420f8a3900220b141cf813d04ce148423a80a3073a03ec01e80e08e9314ec51c865b002328cc04e841f0a7628e416280110d72010c179872301c114262ae85088e8f35ac39d4745821616f451c43bf877e0f1c5254109821204123a1c1e7033611523a0ccd104650b9e1738302867b0cf41a344e39c7a177c71f43c98792138a39fcc6b0df51ae611386b88e7b0254102473b9b021bfa397c9e50ebe271a2f1c2e10bc519ee0c4867a85bb0c8416e4419883e1062396c041191d1cae020837a8b3b371c6e4859d09c51ca66ab8d6a89c723b427147279b021bfc6d345f58bea1bfa381c9df0e051c9641586b68e470b4436983a48463333411843ad8082323c651408b875a015c04541ff813a07fa28ec51d14950afe15f829e86770cec0fc47219056277c06e471f9c7a044c71f46799b5236ec33c8d9c8b2f0a3c0818596896f18bc25b43f386b210041f9442f813a037a216ca3d105625dc4f68394845f10b4117842f0e3b0ca46a6471b8806292a388c409085d172646a81be882b10542e4466593ca19922c0c58102fd192650886488e171c44559870a8e3304d41e94091812205c2310c26d048516a61858620852316a433782908e2f16bc4bf83408e2b1b644bc804a87530ea414847138e6a16a4382471192060fa2385c90307d5154e2f98552878716740b88dc7078637222facd631472355c6b585f48e0720ac1cb46cd8cea0a522a0c5410a62273a10fccaf043e32c2364c18702fd057e09c815e8c73089c1f3462386ba188a2c3c8fb0c71150e216842e88a7371c1df8dc886a3114c1a842578d922e9c12b442f8a8610ba050c6c9174e161c05044ed8a8613b21afc54306bd10b65d386c9085909965d386c904c900be5d3802e86772e9c364833a85672e9c36482b283332e9c0cc40418d920102267c6c9099d002e364800b1906325a0cac6cd03290d4636683508dff150c6cb46fd8d92320237dc6c918fd1be62a18d988aa723ec2a946f788460f9a117c6c90a862e9c6b1822e8227177c0c385d08203040408983948de7001c52546eb800a16ca374c9790dc62592373c9df14750fe61fc82308dc3050c1c046db92ee245c4b246d780920c52369c05f009a195a213c427047d1b462d6817e8a3728dc09f851a8d9f14ec51b46cd947e3a2c29e8e8c8d970e6c51c84d705e20b1420e831c8447050c29e8474843f088c10f81708d9331d40db8c768c3728dc64d8ca70c351b1e1c684448d8b15942ae89ce8d87192c71a436192fe0d82360c3fd03f10eae1d58a770759) (ReplayFast.packedGroup 6 0x1b6c129861681af1aec48b84530dca1b640d180b5146a0b1c13582430d7e1594362867f0a7a139c51f8491027e11e2012c9e1122e067c06b8079004a257419e89c6804b035c0cf810b00f200942f8853906050096356819f1056278448b845301ae211c4248a3900f224dc07a8149138e272429e814d08e2050c51f8491044611040ac8a07146e00940e28a38804b28d40ef8a31022a094c0a985f1033e20ac0ef8a3102a21ab44f080851056009444f814502fe16b41c44025848e20ac21b837501960bac47980250e0e0c6c2c5814682a706fc0a286c8829b17ac0cf810b00f214e41814149833e01e419e414781ca28d207ac917033e0cf43a540d7905627843568917126e067c1d48a3102b6051c47e88f911e603d40a388f311f223f44f0819f075228c40ad882b0d5a245c49b885d029a052406b8a39122e067c35689e102a61ab43f1870082a729340a889d1139228442b283ed04a615b4122414990561ab449b814d10ba050447c818902921ab42f887850fc6115c0df414982fe24f41f187e3066d03d62b78571029227840cf8a3102b620ac3568917126e055408f80f5023e20ac0cf89e10f7e05fc0a282530d6a0baa07aca4d127205fc2f880f5037d05262d8882b0d5a094c03c810d05d61e140e386b50fb21f8c32780e502a6293451a814906c212f41814189829a05040aa811f0de60f8a0a3c9e1033e0ea40ad882b0d5a245c49b855b0ed20ac42068141028e047c0bf85f10e9d051e41589e10d5a245c49b819f03de021451885b1031206b40a38436835b094c175418993c2055c41586ad122e24dc0a0819f03de17c40bf893d029a29342f58a3104a6034c08681ad033e20ac4f086ad122e24dc0a0817f022a0a9c05a80790fc6062445c89c9146e06d43c884ac8313278448b86ad105624dc0a0817f022a0a9c0cf80b5127a05340bf8189045a20cc13e828710fe1b4c47741ad886e28c20adc917141a27444e3815b146e17840d6896f05fa15641808a3482af065c0ab84b483df0534459878502a6051c14d419f8d5a2784446835d1116152c48b897908160c241f0857b12d226ec2b28a0d078e11b44158937029228e420e81ef0ab60ac4206814108e204540bf85f107aa0c1c0cf845688db0d742a583091116223448b857b0aca1d4c51c43d782760b521e3c30914620ea41e382e114710f1e445854b111a245c184857b0aca0d741f3841d14710c1e49b83d7028a0c1a184c88b06122124347430986ba0c242b2874486130c241e38a368613222c446840b122e0c2435d43c782160d74442854b11162234205814312f2245c51c841d12d6139c4f08a3f0a760b1402b85bb08f200d455c83c7093e11b2368c5890c9d152e2b0835d0b7e28e229fca310a961f9c2f98ad50a7d170e2d785c28d931b442cd45518b3e1b240ce429d810a0a7423244278aa2109a3c8c6e30db2068c3558a348f1f1b640d186e3146a09ac125478d922e1e322cdc6d90b66166a217c26d085d0be617c835707cd1e364f086728c8b261c322449385e20d1a065c49309a6021406545fd8bfa05c2322c64514791ae650881e70b29128e29d86b8859f083425182ce8f1728fc16284ca8f1328dc00f801703520e4a2fdc1a904a617ea3c3c2c506d5106611384188f07009c51b41c382d616dc0e14763839e30fc0e84319863228e2348c851104a214c3484533947623ec3b143b78eb614ca05bc0b7076d144e056851288db11b451e440585e2101215cc2b91471037606e8a3a83bf077c51d45c98b9228ea26ec0c309b919ce4e68af9138d0c9e3f68326821304246e346718036005c0ce463b804200740ce436b8a760e920f5c97f0db20cca03fc9170efd019603f802b00c900d618e8035062507a6519809d03d1064e273896a80e7064c0f5807285a328e41688a670639053e4e289c70ce619c40a7836a8c6309743ee82488a67284431d4473947e11dc5418472868725fc2d78342879708e40b586bb017a14ca1dbc40b12fe1e0a084cdc9076d041651985b70c620f2a081c1050212040c1ce45158fce14523c1c6a10c051e062b0878080a728cc211804700a51e0617886f68a27212411c851283d7064c01881ea862b28e42728047062a1a2a374c9170dd1194e3ee86d507b9080e1018a3688db1ab44f0846e85b7194c16d846c8b2b1b8c2ca439b817202ec1cd477f92ee0f3a036c06d08f51c1651f870502e11df619586928c8b1ab43224315954a0c52112c04904491dee2f988fb11651c9643988608d3f14ec1d74687844e15120afc39d02e20e340af45dd94720b1420e868b0132163202bc41d058a015a2bfc7251479101608586da878f022c1ce86870d3d07de36a81f6877f16bc4c3870c86fb25e44b242b39466108c2bf426391f6098a003c8e5077e23ac0034269878e371a10acc9b0565025e5198097042907d651888fb06f9069620285dc833b31846318459146a06940ce41b38366184a07cc54f0aae292a01dca33073a15dc01d826901f207d23bcc25303521802209c0170032006c20940b58d7602d40b547778b5a1872022c2f100891c161ce82bb08ed14fe51888fb0b5e1262294c517059d0c6609a82b906310ce62d78704865f0ce41974083862e020c1894321938e273c0db853e857f0d5c15f42018a52080215cc321057111ae1af84ee864f)) (q (ReplayFast.packedGroup 6 0x16c1d78889010a1b640c383eb11fa15542d9842b04e21e2204fca3f0a760ce451a86d9083a025426b843d0f16027c51985470f02010c113409f835210741788a3b147e135c162843d0a1a11b429d85d5016a027c20e8a3f05e214ec19c8a35044a28ec0c3843d0baa050c162846d09ae28443fe860d0702253c4aa8561044201bc1f584ff0c4618cc2d988fd0cca04340938308813f158403784ff0c66027c2b08633048e0fac25f82430192118c23381db0a7e074a04fc24707d6090c518809f082a0762184c29f146108862b08095147e10f429d835906121a7c231822100b612fc0378632828328e4191841b0639005651c8015002616340a043138a2e14720fdca37013a152454581fa827704ec51f41c58216165209dc35706b604ec31e827309ca0b14023842906960f94189413b94760d641ae813b038a28443678519036e112a0e2ca3d0c2a071209dc35b008e04ea11dc23b0e7e1bec3408222892709cc1214491808213dc118848d804e0dba084c65d0212373a241cc3f0331054e51c82e102a511c627384df12d511b651f84d708e50cd64c3858485df0b1421482ee843b087419a838c88d31d0415c421d8efa087222bc09d0f0d0ec61bd861a85df28e417783b102c510ee3f385c2886f088c3954229808e08a21b7cc990e550b76525869306dd0aa615482dc885f28dc64d8027194616aa19cc339147d10462c38a3a8333066439f86fb0d021d62206c34d03dd102661f84590edd0a9e26782a683e70da41bd84db0c3607ca1fdcd870df90f8e6c3874c87c3361c276422d8c8e08b21ecc6471ae10f56305822c846732ec1194231997608c21e3c76319210e263b18c9280171d8c00541cf839e32421bdc1cf19250da60e7800a84af095c1b442fd84ae0dea13fc257191d08ee11d827e853b08ec1fd4199833209fa060c0c1071102a61f882fc814b0294054412b888a04aa056c0ad05390e862fe8a3882772a0451c821b02761632184c55d06110bae36e82ea838702f40e142b785e20ada1cfca37013a16e20d5c9df1475034e0d580d2829b245c0a642cf8a2e0b3a1cbc64514790e462178a328637042c18d40b18162144a05bc0b3016d0e262d986a70e190a9e26d82a6870f140432441f38e8207ca153c2a703e50d8617483a0869b06641fd41a3946e326c01381a2867304fc0e243379472270c4de888d1116157424983470216179218dc4e709620cca184c3590a99025e51984231466011c04b423f8a6e08fa14fc01f002e094c1c6807d03521112075ca3304da03aa031c35900c50886110829e82331aec2b940d582320352183ca39065a0c72071ca33013a10a4071805f0f0d0c1637f8d6308110c06270823e826728d402384e502650bf64b2810b04350bd651f8139091e0732175c76b0ffa17fa171c1e30ac60652107c20f146d0b7e4428468858f25e40f242c191f6049a15ccd63147208b4275871d0c150ade085877e81db163401a403d81da00f407442b5865a1df210dca39083a086a158c5610b8d050651c8423028107be51a8c4f08b207ba153c61b0e810a8629e84f313890a6e51c841d06310a6631e86aa850f06941f6427d946228f447d882b052e125c08c817e848b00d40b8408b811611da11eca3f05761234239422d89d2358c6b74223847608f20ffc643092904ce51a813f026507be62c873e83bf07fc51b41d984be09bc52541d788061d92054c0a90d2614a20eac3c10d3d071e0d48253049106d6519841f05e9049e2d78126821b0b8c08641ad8e6a120a0d1cca71979062601a808a82b725fc19c415989ce00d20abc6050aa1055650886e882a7107415c414d92f20cfa0a4ca3d13be15fa0a3c39f0c8105161c88a36828328e4160868a825707540ec83cd0ead04a635d807e824b28e46b180c709d5047e09581d6823b16bc182411b8dc617fa08bc9870d5a180a08ac55f02fd043626285d881eb0a8415a40d785420ada069c1290875032e08b811b0f0902d651f84cd091211ca031c52f053100ae09682de804b0474430834d07b10006415819f0d5a278448b8937004a06dc3ad875f0eba28dc35d83971462035c00080b500022784356819f1056245c49b8025036e1d6c3af875d146e035c1cb8a310d760b1c092806301ea1d6c3af875d0d76018c5188a37036e278448b819f0b6216b401588fd11f2094c3568453105624dc51f84910b62091c0728145146a1724065896908221f8c256402b93c2245c3568453105624dc51f849100c628c40cf81570ad605fc08f811d04a6091c07282490c02034c0a28a3504e228cc4b4810d00561042086c663086e043207ac25301ca28d42cd80dc816b02d42d3856f04a6050403180e5146a166c06e402b8fc61a0c255400193c21ab40cf882b122e24dc01281b70eb61d7c3ae8a3701ae0e5c51886bb08a603d40318149004a1d6c3af875d0d762784356819f1056245c49b81b7146e035c0318397146203d4015800106ae1a3c20688fd028d00ae41589e10d5a245c49b82c708a60454015864e829302d4206825311fa091c1248303147e28e416282ed0055051e1f68a3880c715842b286da805728d448b8a3f092214ec0a2896909ce0db451c847900c610740f684a307460dac0158029070d051651f843d096611ca08ac253049103d63ad875f0eba1aec51b81b70d7e) (ReplayFast.packedGroup 6 0x28ec2b28e2f0aba39341868e1d0866376c0708d570bea091c2768da71b3903f66d980e11aae17d412384cf06a2096c2818237032a03041aa8e450d86376c33040e389ce0db41d98522805728cc51f8a3d147228dc13680e3146228d451c8a3d012228fc1758a3b146e376c0138bb9053a32140e7854b0c360a1422c8c8d189e30fc11180410466098415c8d9d06be157436c85651c5e358c4bf85af17a228cc726830d1c3a10cc64d814507f217bc1fd84ed1b4e17d4070833b198a03dc07e87dd0686056c015818b0e72057a071c4fb01c60b140f4853b02de089c1ce805988860162167c3c1059d0bae2b080908457105c1f5410d84560432048ca37012228e404f8a3c82bf00140af422b85e2107408883e6842b1e04088862083eb108c1628686835f0d7444284fa81232ee46428c9b146e009c2a58c8d194602441fc8145989e10dc51a4091946e02440d78a3d0a1e018c51f4091947232145dc854b191a0a740e7861b085e0a14130822d146a358c2f7855b0122331422c8c4f016203846ab85f5048e28ec51f81451b4e36720a2ca3d061a38746ed82150866393471784e881632ee461f8222812328ec51c8a31146a28fc3ee85af044207d451b8a3304da08ac0b7809d009206f405882270599007651b826d0352007400f81451506024210aca3705d633146428bb90a9632346278a3508b2158c51a8bb91472393451885330c220bac51f86d908b206a451e8509053a32140e78cc5054e186c3a082b91bb6358c6d98e1d189e17bc2ad8c3f085208545e7826d0c6228ec6ce827f06a20d942158717070a120433084de8ac7124461f82228ab71dc41d783290bed0bae5188533146a08863fe8a1102361db4175848704411546021872301d1151609e87508a6728e40a38a3e885338746d98d630bde355c2fa824706a2133c12d8ddb0cc2393426f4147946610a41628a37035214ec2a2826d013a0d6c0b78146891b121c2c7816a846716ac2468232886f30fc22c8436894f23ec357804a8823245c2ac428b82da034a121c561146e06a420882430c6601bc04d81c9051507a6519826d03d110f6149853283c7388421e8551046e078c25380c0895b197c25683f31c36153426d44ad9c4210f42a88109095911961a784648ab325e436c896a8aab391429745519c5e141a297c0c51c8214ba2a6c30d147d152e14e81ee8a8f0e2430d45398b1a10741f74053946609cc02945378306121c0f344df9c5e28fc51e8e1d061a137a288c511124e14dc51e86ad085a28ea29bca3901f628da11fc4210aae08fa1bec91706f914be14180c105c514a617982268a3b393426d40718b12058c1138070801327cc004451392fe1aec1e745119472117451b40978182065200aca391466005404b403d8852027401e4505987e08ea27cce4d06a904267178e471c660422276c4f10b6a096c2764465846e1192274c4f10b6a13a205ccdbb01721c9a27acc3f0331136e28384da895b08dc25644f38182078a276c5030cc208dc3618465832a391423244e986ca198426fc5030d86136e11b8e45095b078c232c355018109de6e78276869f0d3c282443d869e38da1f2c64b0a090da66e08dd486a336fc27a42f79b7e3752142c36909b5002e00584da846f39dc11b40c59cee0a12060ce7706a102ce0428464814f031406040a5814e0292056c0b301590ad61f28a3a843b0ad410e420385c2080a086c43d021900064bc800080470bdc011425784f6095a069c44301a509fe2568a3884f708ec13f4137947e139409b422986be13c204cc099045107ee13d81fa8423084414444bd8b3e181425e44cf9b66133a1c1c9190705133e28882471b7d0f8e6d984f51b7e367424f4247848e0f8a266c4cd03f111be5088a3714721f64371841d147e03ec22e84e5058a04fc29d8a3d124e11e44f084050d5a25e401a866708dd02c605886b887af28fc22183d6890b28fc21f8484899b1314010867a841f32c41078cae8043008400f80c6817302e405d868c898b030c062868c897f005c00c80c6897b1a5c0ce426584ca197225ac04108cd0c161828da6891f326c2478a36812f025c0b144b38e760f8a177ca3b110a0bba258c6e312fe28444b34137826e1c12256c5ef07f512ae2cf818a893f3554184448f8e5a123a24cc72d00810ce651c80fb947e14ec19c403b94660e7407d803a838b0bc40e244978b1a16f2184c3d906110c5651c82c508520c5224ac0451469038651b8c9b004e0382084c1091c410fee37c85f907f50f4e01383d2891f328c233c02709ed118e2d685ca84331d1c10c404b930e012c2d9877702fd112e6ab8d630bea35ac6d383e31b8213e412d8dd31baa0d8e2198db31b750bbe1b18a3a858328e426b82ee822b0b0408a442b92fe1c4a073ca3304e6039a079ca3101e617b424c41f78fb207da20dc1a507d5101e6ab84068823092c54382488407139402384230ee9024651b809104050f9647d870284cb36cc13240c7818e28e21d7c24707c10e0651f8323891e04e423c430987f6091e6b18d6a84431aec35c41db9466108c25041d38d2e1b1a0b7ca33008608aa064c5a5082102d651d888d0bd1027e51f82c509ae0bc421e846d013e0e7420e8034804705bc011409f812a28fc29d843d0baa050c19c8a3b083a027c02d87870ac210741788a35058a)))) (q (q (q (ReplayFast.packedGroup 6 0x30a01fca35147e00fc18a8010807f28d40348a35007e11bc0158a3b146628d451f8011146207a43ee8a3704d606a40298a37146a28fc0d4813f146218a400884d905d2059c2b089170d9e01cc15e870b08f20a5c2e8805c80a714ec0aa814d0216139c14d403f946a00fc51b80fb147100fe51a8053146e28fc1078135147628e40158917147e28dc09f853b00220b14272839705c2107401f849d029101be072853b027e09ac037829880e728d451b8343027e09ac107807280a728d451f801101b628f40298565049e28cc29f8a3a81b7014c2b28a35147e004451b853b027e09ac06d818f0136039c151829881cf28dc51f8a3501b60d0c5188a3b0be6014c57e89e10fce1ab44bc85db051a1a3c37285a281b706a451b409984ea14d41804069867228da029ca39146a28c4029875f146e03ec22e8927022d014e51a8a3f09ca0b140088053122e147c0cf8a3a80a728f451d82e1083a0a8c29f8a330132014c0238273040618f4034803e80eb198414081e305d601d2064c34f0a5d029e2d787e712fe1b64053405d9056277c35b4011802206a451b401180ba00440648a3f147228c42378a35076e051a064c21900220174058c75b142228c451d89e50be6077416f88850ce606fc0f3862b117e159a02ec05d043200ac48b8011142225dc1688a31016201fc423830b1476146430f86a3059102c651a80b10a9228fa058c0b100ba08640158011146628c448b8a11059216bc3ee8155029a1b8c08d86a30c3a0b640ae86bb029604741a480db029d02c602e802b122e0044508897705a20c2c3e783828043130426182810041017651c805d146e027c51e405d947215845188a3b11f6261c2d7882b10c200443ee82f100ba0ac431186af0d9628fa047ca3b110a277c21e405d947228d4022402584aa0802010c27700b9004601080110056039c5184021802233146a68a37004e32145dc8c3f0476323464d8ca309ee355401285610162358c6b5802114720bc414e81cf0c361d041ec814504820f541d78ddb005628c42d7821907c6133c10a841d0cc228cc5e782810c220bf4360808f004a28dc2b0857c811f28d462782b304ca28e451f8e2f013e135c11282c507e6386c01a831d0a0e38840478e330e3e1552012c0c9147e159451c8011005628dc518841d058a14ec51f8a39122e261c2d78a3b040a23ec4ef882b075214b435186df07fa042c19a81e507e2009418e8381030e0cba073c917130e16bc51d820511f622144ef882b04c61a8c36f8335004a0792064ca39002200ac5188917130e16bc51d820511f6277c41583a90d461b7c085833503ca009431186ae816f28ec4ef8434811f19bc1cd81ac811b0b1401a40758cc20a0402ec3f309b61594232404d93be221446083748077107431c4011947228fc0088a31083a0b1451b853b0fce1b64047842b147617cc4f2853f146602740d7838a802328e451a8011019228fc2728927083a0b140dc81270a1a153c2ab83b314660d4c0298099008e04ec01d83d70b1a0fbc18f808d009a05c407a832d0c7a292c03a82ca802328e402e8a3100221f9c36c808f08560d9a008c0e70ac2159402e80c9146228dc05b87e70b5e1b644bf8513147e115430c85e7058a14ec07e8381027a0b6417d801081cf017451b8a310b5e1f9c51d88fb13ca14fc51981b50c4203cc3788115016e1aec34880b480bb28e416685570a9e28d4064841d147e13941d980e700a600ec1eb805c876714fc51d42cd9472049e51a83b314621f9c09d82cd0926057c143816902c21c5c2c6812701310ece519853f147503265188a3d122e03221cbca3f058a139423c434384d6146a064ca3d13c228ec2a985f311f610b444686a50d760324335412792fe28c43f3855f024d045e51e8397103e045a093ca310b5e1f9c093834286cf28ec47d82ee843328ec10c8a310be623ec1b38a3d0a1228fa1b3c3370e050d56314857c822f102c08b434382fe17b417d42eb8a9a386a168c6f510922592158c7310d521b541df4219843200ac5188a3b0a5a0812058cbb9146202c40dd82b1189d0ace61f8d4d045e1c4431d859f0ecd072600b81c88523087416842198aba143c0318a3e840b28ec1d4882b11f6277c05a86ba839328dc00f852114fe1c62037c06f0136072410241e9946218a43ee82908043321439d8219004213140f44135946e09ac0d48134850b06a451b424f824617140b2841881872ee40c580f7190a2ee461f823b191a124414280c3097908063498201049d0a166428bb9187e08ec6468a31031612ac248405d946602642c684e5058a017212bcc3f177228c4308825707f20bf464d425b947228cc2ee82b2805700ac51c8a3d01f628da107c53b035209ac09f820b0e7907a60ab80e08317321461f82570315065610784f6831713dc3c1411d823a28c20afc13b0ded056e6dd84bf0e4d04564bf8717022901066428041046502665198273013105160e7828481fb139c1b385ba812311e455c847a80572ee414e8c85039e152c5188a3505d628f40488a3f0056088466282a70c361d0415c85651c5e358c22c8a39146e1574726830d1c3a32346278c3f044612d42f7855b01fa28e45dc829d190a073c2a58a31146a0bac51e8091147e00ac1108cc5054e186c3a082b9191a28dc22c8c4f044612d46b185ef0ab6) (ReplayFast.packedGroup 6 0x36e2d687350af20312054c7590151034621c84728197196c382408981120912064ca3f09ae1092062c5ad088d030e51f8107021e134411e40c18656063205bc40d189e28d461f84590eb20eb205ac5b506c60da2005c3c7001502c61c4800a81531264233836f04610296136816e81430d94050409786f228d2037c407060900ee01d869d0085014e36183e500a601bc04b40a18902140c33080530d8601bc279401189c209bc213400f801e004451c855d05c20d1c0074093893208ca03ac0fd147d01ce270826f047d01be72284f880a7393411b404d8ee20d42021c3e106a100fe1af835080770f84278402b868628da012c0ab014900264838008802b1594150400f802a2844012802b002a003c5188a3b13be221433a803b14661b8c4bc85af068100ee01d8a3503f628fa01dca31001e0094015803b1476221431a80150a321dac3b689df1476232446088cb09a604142e7403b804a00ac51d89df001e00544428a37146219d451f8011122e1bb428c84510a8206dc0fe86530fba25e438a817f1472104c0c384230c320e82012c00f0162005651c8015147e00940158a370aca06a401d826d0492072c1cf403b946628ec012853f0055007600b801c804b28dc00a8565001e004451882e1004a0e9c37b826d12060d7451d89df0cea137401f8073004b004400a85651462024c6ed8c9b146e0ca4662800f1c5e28fc5dc829d14662f3c30884f5076207cc3a08a3b086600ec61f8459037609ec029822d00ea321401380e11aae0f641d78d9d061213c40218025147e010c00a80110aca0432012ce4d004a313c050873b1b4e16d43308281095a130c6b18542804b28dc0d484e504d604fc35580e5047e00940ba84c909120c940c84043801e28ec2198cc517720a745e78a311466184427a83b10e8230fc13d803b0376014c22c8075190a03846ab83d903e608b41d78d9d061213c451b80270352004400a82e11bb6326c19485651c5e28fc70d804d06ca369c2da866100de00546ed800f147610cc6628bb9053a2f3c5188a330c2213d41d88741187e09ec01d81bb00a6116403a8c8501c2355c1ec81f3045a0ebc6ce830909e2386c1b28e2f009a369c2da86610d8628dc01381a900221594021809305c2326c1948a3f06aa313c05483110cbe04247108e33019238f471f83db0936107417c80b480df393425684c3015213fc0378c4e816b0c0c12183ff03b102a65dc8d630a8501d65188a331476010c3138015146e1594007807481270b841fa822a807728fc00a8565146e004451a826b0b820b841a58161007501d64bc888513be19d42f987e70d5a06a43c885150e12034431b86b3052a208c34780ca8087003c00a856500220b840218a31074e240c37b835d1476277c26e8675146e09b4039803f8db216cc16386a90d9a06a401f4073802a159400882e102be28d2021c00f146228ec44289df00861b6433a88fb016e0ad425388c3116e0d12026c7470021010e51b8a3501f6003c51d8a33002a2bf45068a07110a28c44ef867512f223ec415852d0b5e164c05b808f04fa02d435d83d111a61f940f8403f8c620f7200ac015147600ac0078a31110a18d447d882b0099005651c8a3b001e28dc51f803f04da28c44f285f3110a23ec29f897f0b5e0374097859b146a04cc2e08161002900fe51d853f14650086136816f00b9003e51c841d00220b8451f82c5001e28dc02e853b013a09b4021878705a603a436981a903bd003e007802b147614fc519400f947228fc0108a37013a09b40de803f0a76003c4bc86d9083e245c00882e10f0e07d402180e90152024c02f856507d60c041ff82c5146e06a41cf8651040e084421c831e80d32234397405d883e28dc04e826d037a1a1a010c00f007e28c4519822117720a745e78a311466184427a837b001e245c7268a3b007e36cc7178a3f0022331402e85650a9e155c0348c85054e186c3a08c3f0316116436c89790ab20c9c0dd822d08a20fc44c5898d02a628e46b182c5083a17bc0a08035063a156c10f8325042e09a42778a37193603840d48d570bea0d0c1c984cf189e097c11782c31b521d846ce802080d301742b2800f122e28ec4ef803f14621b644bc8559033e1f9c356832713162634362872f0556168c16383b50c121ccc49481510eaa1aca02eca39147e28dc29d8c9b198a28c45198611179e003c726803f1b6638bc0088bb9053a0ca4170841d1ac630fc2048459037609ec1d881f300a61d0427585ef0ab601746428027035203846ab85f5099e091c1a88ddb00ea09941178c4f09ca09ac18c405d887628c2020c2c5083a128a007ca3900220ba4020841f147e28dc27d809d04da04440de81f50086003c1bb82ff06c1010651c8d9d17720a7402e8c85039e00fc51f8a3b0c3628c45198611179e30fc13d8459037601040a28261146e009c12b822d06be06a464d86d9005625e400882e90ac236cc71782c509ae107404f8e1b008a313c19d8d5707b2054c01a85f508960e4c6d384cf1b7601a425c82e50e2a1c4c1c2871f04f2140c3618e45018a0b8c06082831c8238cc7108ddb0cbd01a6137825f05d228fc26b82c5083a0c7419280350a76158423685d3041206240f683a102221e1c2ec84c707890176519853f1475014e64d8ca3146e123c27b80530ce216641094053979e)) (q (ReplayFast.packedGroup 6 0x154030866d147101fe03f8a36803f007c51c408b8606105438d4051835228da010c41d147e048c27282c5013200842868684803f03ec51b40159472005405c8459146e007c51b8077001d007e1358a3f0b82148a00aca37008a28f44bc80b9124e0254007808b04a6069c63081a904d601fc00f837d032606740858a3900a20dc44248015147a18143388113029228ea00ac0bb001e094c0b98179016e093418580150ee628fa05dc083082e108405d826b012a153c34981ab064102ee309830b00b628ea05cca390116003c1428a37003e067405c8a3d147e139411e40b98116003c04a801f033a094c03f8979122e11c402886e7139e0ab415d8a3e80a3221451d401f84a618ec338801f053e17ec0ab8051147a04b41e68979122e04c205bc17302f6092a022ca39008902a64e789c7036e14f40e44013801a004c33b40a792a203a2050c8490bad026e2b481c2812b0d6404a8a3d0a1228fa04ac0951476157419b8a39050e026c2848a3e8137245c4ef882b12ee1d1406a4095812a0b8451c4095801e10042ae83e880d728fc1ce8475028601ac25484e70e0901a624c8068812728fc51d89df02da20ac4bb8917146e0a2c31286888023358c1a681cf0c360a9c3a082b900660042045c001001d01d630680750cf100ce0cc8a35189e1164054402d94720b140714017802e28e41448033080200b4169407f83521e3a021ce1d147a1af46d9804280bf069402f8a3a80df100417340698b561e0a02fca3d10560352026cc85069a073c206861b189e28d461f84590eb2024a021c5a10966010c1b2804d01e9017630f851880b7284428c40578bc63532026c661003b16846d98104800f28fc29d82f50115000651b8a3b003a01bc000855d0ac2144451a8a39147e0b142b2853b00d2249c00380010aba144451a85650ac228e451f82c500de28ec29d8069124a249c4f2801d12fe118c20e85570a9e005c02b809507be0d741d2805f00b60f241de81bf0be617ac06786bb0dde09442bb836c800f01fc2888a350002158436c856512fe28e451f82c500de14ec08a80c70a2228d400085610aba1b642b2897f06e2026c6628a39147e0b140378a3b0a7601a448b8e1d124e045400e8c3f03a207bc20e85570a9e151c0f987410572376c00380b7179e09b404e805d05e61542003cd9d032e36cc4bf84631ac61b6451f85ef04fe01341b280f50cc212040738dc71b920e142d0800701ca353442c81ea80ff1d240ed854480d31b64034845500ea0aba037ca3d122e195451d401d9472107451f82c5000215742a785610aca144451a807f147a28ec44282ab146e01a429d89270cb6029c2888a35000215942ae8561147622141558069187e07440f78c4f0a8e326c51b843300fe387451e8d6308b228e451f80a1070e2eec6628ddb044607cc3a0848f0572367413f822906ca03d433085b5017203dc03781f9003a2f3a05cc0010aba15842888a351ac6159451d8885055601a41c38cc5187e07440f78459189e02845dd8223091e151c3a08a390db225fc03f8a3d146e249c6ce827f0866376c70e81f3057208a41b280f50cc216d44f280dd147e14ec32d8c9b083a0b142ab854f018e1c9c2d087291a9a0b8414480c3063a07e42738bcf061e0ee4002859a814f28cc07581db036a0294136809d019605c407880ef037a10e411381d480df1ca4037871d0e4d028644282ab13ca060c2438537091a05ac358812111721dea034c0690a25026e4bf83870c921f6405e86a1055e1a6c387833e80ff01fc3c68849108e1a3a031c46b0df203f2008c27f002100861f685290605004623580a0800328dc2888a3500421cc436c8a3f00020704298897f03ee029c12c81110a4a09242d8826f1472026c21f8063013e0cf4285833309ce0db400881d70199026e2c18a3a8003144461f81d103de313c2a38a37146a008405d8459147607dc0538cc5177607cc3a08223091e08b404d8a391ac617bc6ce83fb01b609b46ed85e31a9a00042d08e1d007604241b280b9021d036e2888a35004207dc0e38a36817319842da843301cd026e0108583013e28e2010ca3f1472144451a86d9146e14ec4bf811714762794010833706b20cf413380da804328e451f8a371476279408b802112fe14ec162841d0a2228d436c8ddb0bc635340008a3d1ac6026c51b8a3d013e387461f81d103de151c05884d5146a25fc2318a3b070a36746d98a3f021a33143a083d50d7a11ac1b2810f0cc2120405c86f9016e1a345e7872108ad036e2e68721050e036a04dc35d0c460e8c17982ed0636026c29184cb0081045e2888a3512fe118c51b8a3f1472107436c85e314760bbc000828708b628f41ad82f306361634291878a804328dc16280211465045632d8381124e064a088c97f0469043e7178a3f147a387418686c30a3904363ad8a1109fa14043a540db81b61602084cbcf1466326c51b8727099a0c12008ca3f090a004408140fd86ca120407e4105817202ec07340fd8cc203d203ac14300e903d651f8e2f061a014a079c5df147e11d423681390cf903a651a8735095d030e51f82c517c6030c083810307820aa2003c98b131a0db42448006807b09b401e40b7993628dc05b846681cf36cc6ce8a3b09020bdc0ad859c81cb1a9c34a40b99b3a127c2d08d9d1476120417b80b90709) (ReplayFast.packedGroup 6 0x248c492807b002a28d40048a3b110a284437687fd147e0b1429d80750e6e0f2c050876d0b52018405789050d3102260078a37147e0b141fb840303ae034203dc00f146e005451a86ed00a2007c3fe8a3f058a01ec4938089001e28dc00a8a3501221cd4398801f00f614040d480cd1246000451d88850b6e19640f3830b00fe02b401e81d28123003c51b801f002a28d43fe807b0352248c4938001147622143768051147e0b1429d80750b6e19640f3830b00ba00f4035408980fa00f41ce407d946e28fc29d8a350182073203dca37147e14ec03d81a903f901ee0078a37013e28440e28077002a28d43768051147e0b1429d841d08aa139c044802c809730fc0e881ef017900ae51d80bb00b5005651f8a3701f6003c51b82c509ca107451e8015142228dc22e8051124e14ec09f8397058a139420e81c5026a022200ac1a900e600ac0488613002a153c085821d063901261e381a2803f28fc51b800f003e28cc03b8049089e11341604049946e007c024809f147901260248a370a7628fa024ca37003e027c0648a37147628cc00f882b13be28fc0d784950daa284448b8a37001e261c51f8a330846076c05981b7094a12740798113017e061c03e804a808f28dc3c58226803f003c51b804904e2014451d801f147a28fc023807702de148a023ca3700a228ec00f8a3d147e011c29d865a808f003c51b80511476007c51e81db02e208f451b800f1466012451f84d109c209c40d4839f081e0274023816f0d2604f406f840300f5012651b800f147e01440ed8a3b003e28f41ce86e3146e003c51f8a33084603ec03b853b014a0e4451a8523009211d4060c36d0dc1011e007842307ee0eec060401f946e28cc51f81af1422031448b853b0eda1dac00f81c5001e28dc51f81db02e20aec5198423008e28440944047946a011c272813f08fa0c7a033c067146d00560078a3704d6005415240c3818600ea06aca37147e14ec1628322807f28dc29582ce803b387451d803f06ca035400e866081bb15942de40b58d7a014e2d0803b947612cc01d872706ca02d402940938126089a029c66100a50306060800e81b715842df40d7947a245c22940cd84a6003a015ca37035200aa04ac095019902be04a80ae80230254008405b812a016a031c09500c5010e04a804281ab02540874053812a014a067c0950e95031604a8518816702544e34027990a28dc64d8027016502d605a8a3a817f12841c640b980920b4a036c47700da0226044831c812306a405c4081812228fa028c0cf147a245c51b820b001e01f451d808104a60144095404b817e0314025825d0c1d015e13083d500ae28e2067c00f014628da01dc4b30075033651d830b00b5030e05e85a0803b065400e405d8c5e094c02e403f807e1a74114406180c228ca05eca3719360f4a059c575016502ee0aa876b0eda1aea05cc00f0aca184a05bc91712ee0b443e78383061502ce1fc80130e55013e02782d2815f27544f789ca802f005c518406b826e01aa038c4d700e1017e200805e81431b6405040a98b2228f2052c0a51465028e000829e813700042fd4099800232141e34069990a01a2041c61b054e11a2019cc3f0065005e00c80168003000400740818002003a03fc76d096d01ee113843080e3139c22a406f91fa07fa033c6930889018605e845f02d501760598444808b0d5c06b401f836e07f200ac16702d20df2003c007003e153c2ab8565002a2bdc446888b147e011451c80fb146d011651e882b122e25dc1ca804510921792022c05114720b1420e861f01fe28dc01584050521001e445801f0aca005451a888d008a22141ae802109ce017405785130252249c51e8007146d01764428a3f14720b1420e800f00020d7430f81850a5a163401a831d146e17ec29d83ab0702195a003ca3f14720b1420e878b01da001a022c00f00ee28da010c743109207aa00fca39002a007c010888b111a28d40cd8885001e18b455482ed05e61b444bf831b147e0b1451b8077094601942654021911622345088a390c5a042c2f28a39110a003c316835d07da100c508888b111a28d40cd8405147a0bcc17685890216249c492809b014628fa00fca39002a222c446801f04722844007835d0bc618b4554828702160bb41798405147a12c42f286b909ce249c49285a7147e06e408c82c50246096c03883cb065e1b5a00fc00f06ba184c0d981b1092e28e200ac35d0ac216fc51c40138026116451a4013801e008412980150aca004c00f8a851422185c0d9863f00ce02041f3841d1471004e0078a3b008a00542b28c6100ba184c009834b036205ec0be85651472163420e808300dd01765088014804328ec63080151422003c2b2805d069605dc0be8afd0c0a318c0d081a70ce20b540308021147101be4bf8157104a28e42c6841d00f611fc22d83170b621c92030ca3d0226052202ec00f002a15945088613036206cc00f8227092e28e2009c00f002a159400940558aca28443274045801e00542b2806f001e00542b28a110c26116451a401f82ca116451a4015802a116451a4015801e094c04a8015003e28f44bc891700aa011400f8c611476025451e891712f2003c129805100fe25940c98a3902161074041852d06e2212405b830b00b901560ce815700fa28ec4ef80510cd202a43078a3f06ba))) (q (q (ReplayFast.packedGroup 5 0x9c2a781a900e6094c51d853b002a28d4055820d0a2e122c3268067001202140108357057e22340378538803b003c51b8ddb000a33140008c850352026400a8c4f0906186c3a08d9d00ee16340058a3f00e6094c009809f0a7610741f585bd0bc618b420d84150a4a003402b84031a9a019c3498c3f00660c4c0eb80250c9a02143ac849f071e0e6400e4027801e28dc6ed8005198a000464281a90132005462780770b1a007c00b803d179e120c30d87411b3a28fc26884e7001601cc1298013013e14ec20e8927157211542b280dd07d6178c20a8525001a015c61f80330806353416e80250eb2127c230838f003b358c24c801c803f28dc0078a3f09a2139c002800100e606a4129809f0a76005451a865b023e249c28b800d0aca1b6422a4017946e003c0518a3f073a005451a81710db2003c51b8005147e01cc26880770b1a00fc006856509ce027c22a8927008a0022006c00f146e06a4292808a801328dc0078ddb000a000403b81630146031c6ce858d09ce0054642800b198a027c51f82c5083a0c347178455122e3874024874104c200241448d630572353402580b48013003c51b8a3f017201f413882a500520b4a002ca37013e28ec51f82c50a76005451a801f0ffa01443768a11002e0e7400484e708aa249c492865b039a01f40b881430b6e001425481e70c3e01fc2d94009946e376c51f853b058a027c0288017073a00646b180091b66284400a8a350dda28ec20e80d50102032c1e180c702e2249c2208d9d02a611540208d4d001a0604179802d063a2f3c043848306d60eac05881e106ba32bc64d8547019e135464281250aea16ac35e80631c3a0e0c04a4019946e016451f4017946e003c6ed801b0032041c25f86710012027c5088015146a1bb4028801f083a28fc627800112fe08846428d63177601dc1e3800b0a0a186c0298927122e033401e8bcf005e01a413082b900560c6c00b8d4d0086009a029ca37013e25fc00a8a3514221bb451f82c5083a07140c98034805728dc51f82c50a7610743c5858d00d9002651b809f1422005451a86ed147e0b1420e8009038a00ac0ac8454805728dc6ed809f0002005403d8bcf009a313c642800b078e30fc0e881ef0c3609843ac8a11147622140048027045a071451a86ed00a2107451f830d1c5e36740158a37013e00545088a350dda28fc162853b12fe0452015c0c700e200ac6b183a11c3a17bc6a680528013003c51b801f000228ec4428015146a1bb402887fd147e14ec49389230a02196c06681a9001216dc0f3830b0c0e01fc056837f00ba01cc103820d011200dc0b886eb00d5002651b801f0a02) (ReplayFast.packedGroup 4 0x98415c8bbb1af235342828008801b1b640068a1100aa1de41248a3304e2004c47e84bb00be1abc05382da8027003c51b8015146a1b6403b83ed06060bcc18d8065008d00360078005147a25dc48b89df1056005451a80c5056e0404181844900be036435d40098d7a030a002c00f146e001403b8a3f00e6028c0d48253058a14ec20e800901aa020409e858d001a28dc0078077147e14ec1628009010204f42c6841d006900360b880cb007e148c18e821b060e0cac014800d01f2097c1254009801e28dc6ed8005013200046428a3f00e6028c0098cc5013e0b1429d830d1c5e00546278a3509ce13440048443027a034c00c865b0a4e1bc41ce8c3f018e367401e897f179e358c18d804d00661d6404185ef001a15942088e1d00761ca40704009802a28d436c800f146e008451f84d100ee163400f8017007a2f3c00e854f00e6094c20e80090206006c018804e8037006c1038024803728dc00780770b1a28fc039841d01f2075c198853905a600e41134009946e003c0108027147e134403b858d003e005c01e8bcf003a153c2b281db0036139c0398253058a14ec00a8a35039a00240a18357012e14e439c83f7011207643498596804b097c1474021801e28dc04f84e7147e134400080770b1a007c00b803d179e00742b284551246)) (q (ReplayFast.packedGroup 3 0x28dc0078ddb0002321400a8a3f00e606a47178005147a28ec4ef89170012000c70d897705ae02a40968385000e002c51d8a11016e016a005ccc50016159402a87790a4a2f3c006800f000e001451e882b04a6277c0048003052612ec35a8037011d00366d98013187e0fdc2018d9d05860042005c005147a245c4bb8015146a28fc15b8619001210740464009947628dc00781a904a6001451e8015146a20ac4ef891712ee035c09680070136138c0068ddb000a28f44ef80d7025a001c48b8977105600540008c8500160f1c70d8a350aca158403c80b7079e38bc0d18cc51092211c6ce83730e82358c47d884f10ae) (ReplayFast.packedGroup 0 0x28e40008009000a28f4011809301b5000600a8a350db2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8084004006000004020000000000000000000089000000820100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8084004006000004020000000000000000000089000000820100004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8084004006000004020000000000000000000089000000820100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 53, 59, 84, 87, 91, 173, 182, 205, 206, 218, 230, 235, 243] 0x8084004006000004020000000000000000000089000000820100004000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
