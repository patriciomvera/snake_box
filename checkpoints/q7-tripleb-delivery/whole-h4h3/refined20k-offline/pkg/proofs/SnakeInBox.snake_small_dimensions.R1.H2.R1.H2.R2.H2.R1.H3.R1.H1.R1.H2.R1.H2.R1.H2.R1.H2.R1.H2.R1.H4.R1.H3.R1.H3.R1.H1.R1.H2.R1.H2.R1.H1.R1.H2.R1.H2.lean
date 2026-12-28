import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b9)) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x12781e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x14224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba35462895)) (.fork (leaf 0xea1cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1322240c809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x114197) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108175) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1de2bc5582f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe1642b853) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe618c29833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2444688b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635469853)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5d03a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x106a0b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16a2cc51833)) (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f891) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625c49883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc29833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b44682d) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722dc53897)) (.fork (leaf 0xc21642b849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d239c53867)) (.fork (leaf 0x13623445883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1d1)) (.fork (leaf 0xde1ac3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x85)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xde1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae15c29847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4788b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c434831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457831) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x63e)) (leaf 0x1762d459893)) (.fork (leaf 0x1aa1742a845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a2ec5589b)) (.fork (leaf 0xba1542681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x108133) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15226444809) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x101163) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(finish h)⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722d4598a5)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f879) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10d1f7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642a819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c437869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x79072)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43a839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x10617b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61ec39863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1b21642b849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19623c45883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4f01e)) (.fork (leaf 0x1722c454889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde19c31847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x133836))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ea1b)) (.fork (leaf 0x1131a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31843) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x11318f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b454831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bd)) (leaf 0x16e2d459833)) (.fork (leaf 0x1aa1d42c855) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc21742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61d439853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1ae1642b853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf616c1d81b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642a849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635469893)) (.fork (leaf 0x108a0f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x6a054)) (.fork (leaf 0x15e2b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e43a869) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x102a03) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1101c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c48821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de39c53867)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x87)) (.fork (leaf 0x1d22a453889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd219c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae15c29817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x20220430841) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2981b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc48831) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762d459833)) (.fork (leaf 0xea15422815) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61b435863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844f899) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d632c5586b)) (.fork (leaf 0x13625449883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xb215c2a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234448851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc53827) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c31827) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16a2cc52895)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2022043f841) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x112a23)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842f821) (leaf 0x122814))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5382f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61742d84b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c436851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434839) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62dc59893)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43a86d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0xf61bc3582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b21e42c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5a034)) (.fork (leaf 0x1d22e454889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45a839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x10e1e9)) (.fork (leaf 0x14224447889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bb)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xea1642a815) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2f45d89b)) (.fork (leaf 0xc21742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224446889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762cc49833)) (.fork (leaf 0xb215c29817) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc5588f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6704e)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61b43584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f891) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7)) (.fork (leaf 0x1722a453889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x107131) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c841) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b452825) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4780f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c428831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844f899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x12e25449883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xda1341680d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xf21642b855) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3a473867)) (.fork (leaf 0x19226444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f460881)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1a433863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x114a27)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b414))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d4598a5)) (.fork (leaf 0xbe15c29817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2022043f861) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61ac2582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1101f7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10aa13) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e18d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1141df)) (.fork (leaf 0x1021f43d875) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a232463889)) (.fork (leaf 0xf61bc3584b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3646b857)) (.fork (leaf 0xf61cc29833) (leaf 0x130830))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21642b819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19626c45883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5602c)) (.fork (leaf 0x1d22c454889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023045f8bd)) (.fork (leaf 0xde19c31827) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2f45a895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x110a1f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x12223c46889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [94, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bf)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa1642a815) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x10f1c5)) (.fork (leaf 0xde1b435863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21642b855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5388f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1141b3)) (.fork (leaf 0xee1642b817) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043f87d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x73066)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x104a07) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1131c7)) (.fork (leaf 0xde1ac3184b) (leaf 0x128820))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1762ac4d83b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xf21642b849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c53867)) (.fork (leaf 0x15623c45883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x4e01c)) (.fork (leaf 0x1d22a452889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d45683d)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x11218f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e22c457831) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4c821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b855) (leaf 0xb8569236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c63867)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xde1ac3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1a433863) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xae14c23817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x2022043e841) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842e859) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2fc588af) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4888f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c436831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a324628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe15c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec39833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b819) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5b036)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x20238440861)) (.fork (leaf 0x1622bc568a9) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x123896))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de3ac738af)) (.fork (leaf 0x111197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x105175) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1101e9)) (.fork (leaf 0x16224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5582b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22ec3f087da85771f843f28b74852f3f5c0b58fd88527208440f814c85231dc454b428f84720a82146c76715350a1e3e98c090fa90a163ca8c090f250a0e5828b1116e909ae6f7826b1be10a064808aef146908b61168b6484f725c40a64279874a2d8a13bc5ad16d109c61a8834b0291021604286a316c9089e1ad822684b7057c40787250e39095e0c484e884ab2da4407825395e62b7a128c7470fa5093e0af87250eda1c72126c2ab17820a92125c44d0892055a124c8b3116a2dd2123cae316d10916306824103960a82119c4b70ba216a2118ca0d14222dd2114c9bf045108be5038a0116e908b6092898d0453270c0ac422786aa0522112cb5f0ba2025412c42218fba30143eb421f896e2d9c57e8212843b1a8c5ab8103043704dc09c815684332c0457985b0842f17542d4421391fe29a451b421192aa25640a6420f8b5208361f183e1029108265af8263175e097a103c171012a177412c412596ca2624092898c840b2d5c244807f01f5080e1eb83d5029108061d583b102ad07fe7fc90088317062c72a41fd8316394a0fdc18b1ca107e60c58e4e83ef062c7264109821235920fac1091ac507ce0848d6083e304246af41ef821235720b9c1731aad07b60b98d5483d705cc6a941e982e635420f3c1731a9d05d60ba8d3883cb05d469b41e382ea34d20f0c1751a65077e0ba8d3083bb066466b41d7833233520eac19919a5074e0cc8cd08393034c65a4193832632920dfc193194506560ca8c96833b065464a4177990e06740bb8c788377067463a41b996a219a20d9cb590136127c09441af8dc222920d5c3dd0291069e3a087da83472d8c2a78331073906863ef872b0f35067e00388b310fa238a0cdc7110e262dd20cbc15d0d3a257c34b412d825a2d620c8ce691cd6063e1998b62831739240008e4a80472d640948023025d05fe03f807a813f027c5af41759a5a057c69741739a9635340b8c74f16be062c5b3416f9a762ea469e411d9ace35a43b441099ab2058c6ad40d79a020424681400b8016344c6808d03023a002c0c681991a26035c6638cd719d2002c68a8cf119f5047666d8ba319b9035e6818d01197a2e6465f400b833e035c0cc8cd9031a332c0cb8cbb032632ac08e817102e605d40bf816f0016401c8028c3a8017002c624416f82de315a0bfc18f18c105d60bf8c6e82e705d463f417182e2323a08ec1911939035e0cc818d01a6064c0ca8ced19de336c66e8cd7198e332465e8cbf196e329464b811d02ee05cc63b8c7918e6319c06b8c64823b321c6408c83023a066a0cfccf119fd06760ce8c6302b631920cec17318cd066e3768b58833333340b08cce831b034c0cb8cb881a706640cd818d02ee05cc6448c8b190631dc63c8c7318ce034c632419b832a32620ccc193194d065e0cb81950322326a0cbc1931951065664880031925064e64f815d194106460b8818d191905c60ba817118f905d60bf817518d905fe0c7817f18bd063e0c78191200a400c61c41918016311a0c7c16f18a906360b8817718f505c60ba817118d505d60bf817518b905fe0bf818d2006400461b418d801631120bfc16f18a505de0b8817318d105c60ba817118b505d60ba817720023ffc61a41778016310a0bac16f18a105ce0b88c5902e605d47fe8ffb186105d60058c3e82e705bc626417182e205cc7ff8ffd186505ce0058c4082e3313c0b7cb531895002e5a78c3c801300245f5800a82db00245f4800a82d700245f3800a82cf00245f2800a82cb00245ef800a800f00245e3800a800b00145c2800682c700145c1800682c300145c08006800700145bf8006800300045be800282bf00045bd800282bb00045bc800282b700045bb800282b32d545a88b7082af2d4c5a78b6e829b2d445aa8b6c82932d3c5a98b6a828f2cf400541459666002a0a1cb2f00150506566800a826328940054127924a001a092c923000d048e473800282432384005411f8eba001a08dc75b000d04663ac8006822f1d5c00341158ea2001a089c6d5000d043e3698006821b1b44003410b8d9e001a082c6cd000d03b6365800681d71b2400340e98d8e001a073c6c5000d038e361800681c31a2c00140dd8d0a001a06dc683000d036633e800681af194400140d38c9e000a060c0070c92001205cc0070c8e001205bc0070c8a001205ac0070c860012059c0030c820002058c0030c760002057c0030c720002056c0030c6e0002055c0090c6a002a054c0090c66002a053c0090c5e002a052c0090c5a002a051c0090c56002a050c0090c52002a04ec0090c4e002a046c5ed0011022e2f480088113179400440878ad20022040c33d000901f619d800480f30ce40024077866a001203ac309000101ce183800080e30c14000406f86020002036c2fb000101ae0d1800480cf0674002406583360012031c197000901860ca800480bf059c000405d82ca000202dc163000101660ad800080af02dc002405581660012027c0af0009010e0568004807f02ac00240398152001201ac0a7000900a60528004804f019c002402580b60012011c057000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x38da0f4c3931c8907860fd81e1078238d20f0c3931c85074e0fc81d3078238ca0e9c3931c8106fe0df81f3032a350c0f541bf823a35ba0ddc1bb03e207a40f08d40837704746b6419d83a60dc41bd81bf033a06ec1ca44a98e6a2d72253c03d16ad1296394880f05f112867998f3109423cc42458f32894328245b2420f96d2173c107449b96d21754107449582ba1a6c34b436b8fbe0daa1dbcb670b9e0eda246ca970aba2d8a1b7c00106dd02ee0ae80bb012a01ea187cabf16ce2b1418784f285f7057c17d448382ba026403d42d982ca2744513400980120b6212ccb5f09c6139c12c43e596d20f9410b423384662da2240c6e51012065a23bc9f517f627f223acb5d108e2fc4422447396d216cc5e085ac81db03b45ac44718b622da2236c5a916d111ae2748b6688d3210c5ae446790822d7220ac41516c9119600088ec82cf059c567446394c22d9a230ca5b16cd117652c8b6682db05b430f40ff81fe2d5a22dc98b16c90c2e000830a88af26345b2445582ca289a0b4c15f02d1114e0b284b48837106c5b240f981f22d5a081c10316ad03ee07d8b5681fb03f45ab410182022d5a228c15b00550d260028348889f13ac5b3444989e62d9a21ac4f116cd10ce2778b66834b058c0d24069800601a217cc15f0e39097612e8b5e84bf097c5af4007800e0be2130c26116bd0e7e1cf8b62885f05b459f43a7874e2d8a1cec39d16c5109e5718b68884700245a3442195ba2da220fc83f16b910765728b6888332b845b4441795be2da2095c12b16b104a60948b58881b16ac5b444098e062d62203c15d0d2d100e3838b5888031bf45ac43ff8dfe2d621fec70116b10fee004862487cf13dc27e8b7283c71d9c555879883ab2ac419d8a34832b078c0ea8d211a46346468b8cf116ae04fc5ac8d011a0e33d40ca8cdb0dc633720eac1d51a020f9c5ab8cf119ea065466d80c319b90fe616682ac860b3c341828f0e87eb0d7c1b2814882eb2d9c2ec8b67031205d21f9c9f3184a27e21f8cd9b0fce36721f6c0090c0e1892097c12f16b1069e3ef81a6822b088408a87e302b10fae4e889d716e90e561ca8c8483ab0754685438987123f321f4c3891f950f9e0ea8d0c86f70dec658437186e233021eccfa71f520f642ae8b6687bb15642a48b7287b33e9c5608fa887a73aec1d98ebc87a33c344e28f0e879f0dfc0408380878700140ab43c19c5e0b4471643bf9bfe378c6ed43bd96ae03ec5ce80f887772824502834f06fd0ee62ab8b62876f0cc42794383870e2e241c143a996be17640498378874b08bc4fc43a38d462d5c0818b8901fd06b62aa81ad0a610e863b6877502990e6e59c866a85a30b445af439985660a8a1cbc2430482052219fc467138a2d920ebc67303930e8c5b141998f0a1e1c0a6418d89da2d9a0bac55b067d05ce0ad865e82df1e043bc814c8213257c4ad814c820f2a8c1a240df8896111c5b940d79d760efc75e40d393ee30a44f9400b82de0e5c0848173032635240ba81d70392002c069818d033234a468b8d2b19b633c406b8cdb1a2e32b406f8b5681af32d466480d719ba336c68c8d17197a32fc08386eb16b1035e66b8cc519aa33ac67d80d71a1d07260e48ce519e233e20ebccf103ae33ec688800b1a550e5e08e8d7282df361c6c283971aea05ba1cbc1931a8a07b40fa81e5823a35c20c9c1e5072e0754688819303ae33f21cbcd2703aa342c6808d031a4a34645d38d1683ab064c6788cf8832b05dc670419382ee0724673417783aa0e5c1cc8193032a0e540bb439986f632ca1cbc37119850e561ca8b59190619cc64043959902014c64143939c76001c71e43919cee001473c438f9d0a24ec743438d9e7a0b8c79f438b9f3a2ad47cf43899f920cec7e3437d9fd205b47f541dd9fe200247f941d7839233ac0ee8371031a331a0e4c1d706fa0dec0e4437d86e233121bdccad16ba32bc0428b5686f309645af437796ba2bc41bac731107d0dc665e809f197d0dbe194835f06150db647f899086d71d043ec4369908a2d721b3c171013e0962128c25102990d767c084fb1f050d6651c8c2114750d5e4c38b6486a720f45ae41158fa604543eb434796be098412c809302ae09b41338b7283570f640d5426384c62d7a1a2ca9118222a621a1c5af16d10d0646486fc80f310e403c843e867f0cc4274433d96c6127c025839c86772bfc5ae43398a6614dc5b94337830e096219ac0c501920522199c4c309820522196c5350a722dca193cb6305c60e9a190cb65131a30844c740e796b21c0407386fc863f0a8c1568bc511490c764c48b6486373e045368f82863327544ed8158862f080413c430f86622d8a029c05316c509d66f782751be109ee4b9827a805b00b45ab430d925a0532184cfcf0bbe3f42183c7db17de1f62182c9cf13960562181c3a116c50c066d08db685ff26445b242fd8ed60bee393871c81db038c076870285ef3ec40b38fb285eb2ef415142f39e1a113c787413382662d62178c15911f62642177c3c90b5d0bb676f8ef485d73d240b28f4a85cf3f4c17342e997b216c214bc2971fb90b9e14b8fda85cb299c5328b7485c712845b142e18ec21d1c12d42df961e2c0c5ba42dd8e062fbc38242d9961e233c5a342d594ba2d9a164c771152d0b165b1854f07450b0e3968158857f201c38e42bd8ec6)) (q (ReplayFast.packedGroup 6 0x34f21ecc3d916c5174e0ce8b568b973f9c0ee42d3832a064a0d4c0bf05a606a2014c035005203fa017c0bf036a00ba2e4c1b70b8f153c29845c58dbe19c42af45c196ce0cc41fbc54f08d50fbe15c81ff083d01061fb83ef01f500b6020802d08a116fe53c8a7702b107160e181c5152116f61718a13088505ce36f867102e504fe68c813f1a2d16ee23e84788b671cbc2d8c8f71469033e06780cd13e916be19884970885102636d86df029910063f181e38ece078a017c04b005e114206cc40901b210022d6caab051916ae55887310509160e0a6816f0e76160a185c32b061516a6386870b16e90ed61da81568afb0b2c2be45a78fbe05622d0cb5d08ce2ff4234417799e205da2cfc03d01f507fe3988b5c833b07fc01e819c8b373b142cbce9b1d5d16567c08a791f0508566cd82151b39117e786845f1e1d15de5b3818d179a10d220ccf631ee90c762bb87988633366c3fa8d9c8227176c2e7841881d73c3418c8f0e81c703ac0718456820b044c082845682170bfc085831c83430ae41598aab034108de11a8237029106a615981a90549164e6f7887f1be11646551872f0501163615b82b116e5162e01e80fc8b131c7c17c4587810a03ea0a5cd191a2e052c0a881568b0b0be40a64117822e0da22c1c14d0e420be22c0cf051e3115fe72b83151cb115f60e182a08ae315dc2b8457b859a0a3a06dc79501b61e6a2bcc3a11521078e0f1857797fa1e5a19fc33f02ad108e56184228aeb1d843b2814c8ae737346f145718f261e6415c87690499100e1508bb3054d0bc62018bf507f908b65b2822d04521a84178456f8d66101a2b6c2b105820a9a2b5c41f020a0da22b4c731156a28ea065c46d0baa2d7a063c0c70196052218ac903062a2d922b3c53b00760dfa2b2c25d1756097a2b1c8ab0ec622920aac1cb039a06aa0a9c15502a62dca2b0c09f013610022afc66502e504365b2869d15fa132a074c0e9021a10222abc76b05f5132e5b289010995049e51d81271469154e4558771114915465348a6b02b1125635284948a9b2bc420b426396be09845cd82628a971dc45528a9a8a8f0c441854545865e0c2a2a1c23916bd14e625f84bd029114be16582b303520ab20becb5f02fa09bc12e452b96d22bbc20b41c78062071c22845238db2101a290c93913e5122e504848b16c9133e78c8f1b05e63c047718eec89972d94502831c82072d5c0818b9301f913265b385d9030e11aa263c08301fd13167b08f7283f73d5c79a81fa896b3c44791419183223c0a259cee91e0512c67748efc895f3b0476b43939d2e3aaa1c7c393071d12b66fa8e0a895737246ef43c19b92379208ec11d1b250e466bd8d9283ef04746c641eb9af636320e9c19109923bfa0c8c191098e3baa0c8c191098a3b620c8c19107823b0a0c8c19107223ab20c8c19103a607ac0fb8e5e8323064474c41d38956074c25a8e22895707bc2598e0c83df07bc2588df683df07bc2578de083df07bc2568dca83df07bc2558db883df079c0f78da283cf04740f38d8e82ff0574009820302fd04760ef811d1af900ae007800d02b6012c138802a80f70574062807f046e01ea15fc77702be1d1c39482be85fb057c40f82fc87172cec595437d967229f20ddcb3912a105de0bb8d0703760e2c68f41df82ee077c1be8d088713132c1c442f785ee133a28ec4cb099d146e7bf8f8e8a2f3df47c745139efe3e32287cf7d1f1914267ae8f6c8a0f3d747b544fd9e5a0dc227bcf0b1e3d13ce7848f1e89e33c2c78e44ef9e123c72276cedf1ded13ae75b8ecc89d33ae476644e59d723b3a271c1f91d45062e70b818a89bb38640c544db9bda380a26ccdbf1ba9002e0058dae89af002c6d6417789ae05dc67144d799be33da0eecfe103b907d67ef81dc83db3f847f241e59fbe3f920c9c1931b2d06fe0c98d948017064c0058d98832b06fc6bf419389ae07940fa81ed032a064c6a344d7837e360a269c1bf1b0107767f181dc852f3f5414b43899f8a0e22267cfc307110fa67e083e8899b3efc1f442f79f360bda265cf9905ed0e567cb8394871b3e541ca437b9f260dea1b8cf3b06e107f679c81fc85d73cdc175838d1e850bae1758f4e89933b9c263ced5098b3afc1e0cea90723064474a41f99cce07e20f9ce6503e507c673081f0871f39740f5419183ee0e3c1c88e5b032239b21c8c3911cf50e3e1c78e88831738ac0c541e99c5207a20f0ce2503c10e4e71081d283ef12d40fb83931c3e0f047184393872638fa25ace09096737cc258cddd095f371c256cdb50957367c0f7cd8b03cf04746bc41df9a3a06ea08ec38b023a07bc0f38d3f1a36077a08ec11d1ad50e2e682837d99be33ca0cecc73033907fe638819c83bb07fc0ee837d1fdd07760ee8ff683ff07fc1c5837d1fd90e2e0ee8ff485ef0bdc7d7838b1f490bde17b8fb8872b0e547d6838b1f450e5617b8fb686f70dec7d5838b1f410dee17b8fb486e30dc41c68f4686e30bac7a941fd83fa0e347a241fd85d63d420fdc1fb071a3d020fdc2eb1e9907e60fc81fb032239d20fdc3911d0507e61c78e9083e707cc0fc81911ce507e61c88e8083e70e3c74741f183e207cc0c88e7083e70e4473f41f1871e3a320f5c1eb03e2064473741f1872239f20f5c38f1d15062e0c581eb078238e20f5c3931c8d07a60fe81e90782) (ReplayFast.packedGroup 6 0x10e223dc5cf0bb6109a1e2c47b078a11e22f6ceb50bd9094e5b4895d04a51b061e88ef88d7f2bc45ae45e78256179c0ab45ff8c322d722bec5ff173e15f235ec59316b91aee6fd8dc3095519062f386408237036c08d879a8d7325fc4be8a34876b284c35c40d79d763af406b83b487731f743ed805307720e7235cc409029a24cc4fd441f96ba1a74409841e8d6f22a44588b748d6b122c50285668d63202c27e464182561902030cb5f059a097c03083788d5f018c22446ab8a9e13d2354c2cd06f10fde1fb8b668d4f1f7c3cc46a3811e04ca34bc9390d2d1a7e4988a0508ed065e40981968c03153c30041c996c60e9c5c781c88d37203c409814c890b123c242425784ae2d9a34bc6df0d01142e336850b152d095e2ad82568aff387432b8e1a832715fc0c986951b21064e0c98da88d2b366c6ce8bbb1b111a4e7698ed1079a25845b2469196ba2bc420f468f8e62240451a468d8e1e1c540ac425796ce174412b468b92622afc5518a9a877b2d5c244803b07791a2651b8c1f14750636009800f16ce14e42e8818703191a1e54c8c0d151d0bd606682b3054b0bd4152445796ca282422b4685818609ec4f946738fbe1cb43cd40538ce6014c5ac4683879a25745b246138c261192340c969142627ca33fcabf051919f61518ba1055115e6552857889b7136c6f38dda8cf71834199846c8cf32bc451a462392722a42284cb5d15e215aa283c2390bf1051651a814514710dc61b8850883e30dc428341e183c207c20dfc1bf1b5115fe0c98daa8a13188c28441f98c463da20f9c1f30afe07e4752467783e63a8233ac1f31d3d19b62ae8abf16cd15762ae8b628caf22dc5ae464d802a195a2e2c0b1015a24e432645ad957e16b22b7c9530d3a15ba15cc7650b8907fe15982b903fe1e6a335cabf16ce2d8c198855d08d50d7e15982b903fe1e52065c80b16d22034065435b90121a7429141c786b6071a0bfc00d02fd0c2e1af830a87ab12f41ea435586aa12e419746479f023e0c1ae86468c2b18545b242f9900e1c943b582f88cd30c545a889048723134c1c844c7898e2d5a312c62516bd198e409880f0cc324e449b814c8cbf2c5420e465d95de049a32dc4b90976052232cc80b082d114625b8b66861712e418541fd9e5207f2026c04d08a1195e29c830a8cab1ca417c4625859a08222fecafb085d162639d858881a3034406a81488187030c5ab44a18942141a099cb59025e2e3c09945cb9e2a0bae3128f2505d515962b28b5e8b4f1f8c2d3411b8236056228dcf5f1ec63dec28d851d052e172c17384cd0bfa0e3225acaf7085d119647c846483f712d40fd465392c20f245b2430d92660c32328cb69081a2f6c238464f836206d40a4464d957e05bc54744358e622a9451a43e79bc637e20efcb5719e2077a13ac93708c909ae13a826b16e501f6235807d08690f561ea83cf86220d2c185413b839a00341ad80310c9103d609d813d07ce086a079c0f301ea0f3c10d464b85522e7c15043f392d2284c1f9430396c607245e5830285bb0b745ac464982920cd422846478a022dca322cb5f0bb20cda321cdef0c3237c2242c48516e5140e7948f7903fa118e3118f66887f061c2bb412b8a0629b45b3412982522e74095443d887e2f2c21e446196ce118c6028460810b02145ab46418b7e000c0ab463f946e2ffc51e463d800611640ab463b84020e9a0c2c18508d518e604d8b5e82f7000c0ac406796ce05ec0b48067031918de3148b5e8c6b2d7c1308b9504b918ce24485668a4327cc2908937052518c649885ac8b6316c40a6462f84f62b9a315c62b16b918b658a8ae68c57202c1bb40c381861b8c5ac45bb8ba2177c213453f807614fc1bf456f8db615ba11dc23b16bd010e07d804301f9085e5b48239042d08ae1e280cd092e16ea111cd9b1b3a088c11581568c53127c2eec09b0871174e09d813d16e50cbe1e3832f0a8d13f6464856287b3183420b41df82ee077c09f8d0083ef058c0ac419d8bba36245ab819d19e207dc18083f087130f641c444a1894213f20fdcf55094207ea1bdc3d906f50bae25082ea89a71774269438f8afe0e3a0f8c57f03e107ce2bf81f289c715fc27141bf8bba06fa0cac5dd032904762e985dd0239064e2ee819283a7174c2bf85dd03a5189e2e985dd03ed07be2e985dd03de382a0f3c5dd0ba6079a0efc5dd0ba6077a0bbc5dd0ba605da26cc00b09b106462ee857f0ba6064228ec3d90a390bde1ec82f6872b0f641ca438d87b20e32284cf550a11141e7aa850683fb12840fe437189423cbc1b846259eaa3d62311cf551eb518860c38168838306f40e081488c3f072c0e681488c3b0efc6e18dcc8c372a745508b748c33220443f8158825b2d6424f812f025a025c02581488c2f23243be88a48c2b116c60e84568c27258c4b2814c8c13208c0654605876200dc1c24601891a2a5c55f8b66810b02145ae44d789ae05322ffc1c305960aa22fecf891f160c6c7b88f748bf30b3405f82a68beb0acc0db82aa8be70eb41d78b728be3080419283a68bdf202c5af823b05960aaa2f6cb6307a63b222f5c3d31d8917a614b84cd05ce172a2f3ca6d0a0a2d9a2f2c2e30739178e5518a988bc322ac5ae44d795de0b4e47c8a348017177426b85e11b120854169800a8bc306fc0054215842a35d22eecd3b0952))) (q (q (ReplayFast.packedGroup 6 0x7a237fcf810bce3e0a37ecda500dd0f361e685ca812f0f8c04b46f783fa3c5423182eb05f91b661f186d881f33b1407c46eb96d22bcc40984168d930b6c0d946a983361542349c1eb04f11a4601c805708790d261d58348812f025c21c43e984f2373a1bdc279095507de7868f0f08be07da08fc37b07d2047a128ce9d1d5d07de4ed81f682df05bc12846739d8a03e47764415882a03e232ccf010b9518f65778ae683c3383c0f044cf84f2373c6f1406181360182027cf0509ee133c25081fd0a1e118c7bc8f89071a013a31dcaa5152d189e5b4869b04a500fe01f8200897712ec07c4387870e2e2c1c246199f0200d47c141c78fbe1cb43cc4049809202f40e3430986120522015c031005517ae1ed847f019a11e2094c09b025117a63a382f88b7f281449889fe87270534359835a85db0e4c176459b91fe28fa2bfcb6915e619621bacb5d15fa0dd22aecdef0dfe37c229ec747049d146e3548b5e89db0a4c30b44d98ece2a943394115834e05643378114899b0b44325442b9b1210aa25dcea716c63a4c1e9859a895f0e5c236442b84fa10aa24ec395009d123637f8156885709e41f844159d4e2d8c74e8eaf0bd50f367868f0f08be18f407543b991fe1bda1d4cdef1bf10dce092810502b10aa615782c105510c26106836e8603133408f41df8dd6077a17ec3090a35067637586fd03390bb634984ae85cf1a4c27642978d260bb208ec6eb0239074e34986fd0dd615fc0e9427d8dd6189a0f7c6eb0dfa07ba0bbc6eb02ed09e637e830084c71bf426c400b8dfa002c6df8dd683231a4c37e86eb0afe06420d1c309052d047e18482e681f31a4c76d40e58dfa36f2037c6fd1b7501963498edc80b300cc015404f86120bdc2f440358bce05842df400781860a6c13e829f05160a5405f80c9006a2d8c0378007009e24ec49c805905360a5403780e500ca18845af406585362a9414f828b052a02fc0648b6300de001c027893712720a4c577870f12760cd4106864d062a28d43988b5c80b32d94197833502be198413d811f034601645b284890792191413183a9013e019430c80f90d91068e3858b5c823f18845af40f9806e03e2072c0c305360a7c1458295017e03245b1806f000e013c4ae893712720a4c5778ae70e061c3c49d8b5909520394254815f0cc2125408f8059149615dc1d4864081cb0cd4106864d062a28d4552404f92760cc45ac8b69041e173c0af846d0cc20f341e48b65009e05a425480e50346014c1d48331040209e421586448347068c2ae855b11921df43e98b5f06ce1c220d1c4f508d629b408f4199895228da08fc359154903960b4806504c5013e0c38b5e800f01bc5b18331006a02fc5ac80cd0192031414a828b053e09f414d80c300e6153c00380bf16b2030c5ae86b0800f2da410786510c76173c5b2846d01a60f3417189f5069e122c2e380e5064e14f429b8533075a0dcc1d580f90ee2232454d83fb157e19ac1878067030a05c4044815707722dcc02787e7000d03961718327004a068a039caa50ee22a42037c0c9018a14e425d8b69093a0324062853916d201bc4b9870b16b901be037807300ea000406480c50a722da425d8b63066200d413e81990af224c449c866105261c3c5b284890c0a1c0c34880e508361054226833b154a0bf43938a3b023e1234389469196d2000449c82930e1e2d94244872700020a4c07c80850bc21a4224ec33502be1c5c35f8aa5093a2a4238bcb69127209ec3858b5c8e2705c4388c5e7089d1c3e5b4895d0a551c3639486788e172da45788658893b224c3c3827b082d00d605f80c9018a0a54145829f006a12745b485cf0a7211b410783c916ca057c1e68b590e161984322809f0e111c2e1a28aa48e130d6c5ae449d817e2d6406186b116b900d624e84bb017e2d64064829505160a7c14d80c3006918ee5b485cf079219ea01acb63069e00d43588b5c806b2d7c5b18331041e085c32281870c4200d40328262806b2d8c01a842b0c7512762a78b6287f712741fd47078cce056225dc4bb09720cd2382c90108b11c0e2ec8b5e86130c245af43bf9bd20efa380c1710bb6295c2bb411f94ae091a08bc11f022d1bfe1398b5e8dfb36c411d8db28df7376c6f3861c8d9f3dd478a86ce8df3118c7bc44a7894e0dfa37bca6914790f2e256838e80f702641e5807a8c7f052419a820d0905110e534863e888311045cd84428deb37bc1378df087cf09cc6e18df11b9a0f9a379c2cd036e0acc05f860d05591bc616680bf0be91bbe68c8d170e321c5c5ba4423942a108a0f3c6eb16b2340c09f81e68ddb077c375ccdb01863372374cdcf1bc61aea177c5d505dd1aa604d86a88dcf19d475946e3925e24d40a646d9813210e236bc807101205321abcb6506ae30a422d445996ca281417f42b992660ae20c2cb670a720cc40c241f788b227540fb45dd8bb2177236ac3310bb218a2366c09b0d991b4e0f08df91c1d1b4602e83788d9f0bac7b146cd88722f5c21d46cb8d9610820f0c57f03c10e3e2bf838e83d315fc0f444dd8afe13720c5c57f03151b2e60b841c8d932d940ab824b0626106a363c645046a2d7a0fbc1f702ad1866042840710262d722dcc61904c5018e5b38331076e018c235416d8b7205b2362c60d0af90f361e6896116c91b0e3448127023e056201fc443007e) (ReplayFast.packedGroup 6 0x197c5b4443b8bb210ea16dc03d01f503a607480ed05b50e761a68b62804b0e9c012839c8703142c1c0405f80be1b42349c163060900fe5b1803f06620e9a338c66d152d12767c28fbb093911265b38449175e10ca19fcf0f08be0cfa1a0cb590ce21b741a0469190162bc421342a1826e131a11bc2cd046e0a82284c73115e2049a20fcaef083d08fe5ae880b16ba1cc4455850880ff01fc11f462b810a18aa347c73115e228ea33cc2f31e3119763ae8b5c8873005c008820d0baa10e2305caa30689124e37e83f0887f36246ba83f10d250ed6357846a81632d9c2e8843e815b02c405680af076904f615c82e1029904be5ac813d092604ba03bcb6300ee0eac1c145ff957e18c22eecb57006e04e407e45b99e2e0baa1bbc37716b916960ab8201064a07222bfc7310cf10dde40588ab06ed15a618281fa8acb2bc44b4862c8abf0b4425a41178ad6045c0ac417d82fa2da21cfcbd1073d11ce5b485cf0a7211ca1b7c4c106dd155655f8a968a870524138804c83831a1c6088392809b070402644e38566138a25ac17106f1119e0a684090abd11960d585dc883f2da44ae841687272a94548437599e20e3a1a3cb591a0604fc13e410d96ca257c08642e596d209ec20b42db96ba2bc42334277940e12d210fc53b0b91060e3718465029902661a7809882fb174413b40c783060d1a04cc09916b201445af82db02522d5a04cc0c716ba02644ae857e818f2d744558afd0e62026420f80c70ede1dac55284d6818f2d7445580990c562d5c35087310c1a2a9406384c10986169410f8359066a046c2978b5e818f19741ac86a3023502665ae8afd0e6222ac04c876f0ed62a9451a88f90dae1d740a6409996d20b940638555154a256c4a98b6912c22d744558b5f0baa150c57e82e50d1e1cc410f8393146a25d45ab837506a61b5c0ad8333013215940be86910bfe080406d853b070515565528b5d11561b845af85d50a8612dc5b38731043e130c2608be315fa28d41ac88f916ae155445283350dae14bc0ad82c301b60ccc350809906a617fc2b242e58ee22a941728b5d11562da45af823915fa05d42218731146a23e436b815b0c1a0b2c351849b0586036c0c186a10b720d4a2aaca6714ca22f4467874e85cb182c5ae8afd16d2031c3708b5f02ea22ac2aa88a50ed222f430682e50ad21d22305cb6916be08e43b2860c818f2da4305876d0982130c0638b568edb2da41ed821716bd0b0e06d82c28ed32d7457e88ab06ea260421a444391fe110a35bc0990d6d1cb6552872c89df0a5c277476592ba0f923afc533075e0e0a063c49707b6031a3aec69d06e91d6e45587310f351cb63968a6b06b11d6635088488eaf2bf4347475591f210d223ac32502ad04665ae872b0f36046423a42c38aa228ec1dc82c28ea7046c51d428195621cc4140468f95621a3a3a8c6610a951d3e11782e48e9b2a9451a474b8a0213ec5b944798d22055a1c9c31507262d72063c0c708fe11e23a4c53103850e4e5528afd0e6228d2108c2110725018e5b385cf00c51d165ac805105b604a23a1cb670b9e1702354c053060517365328a670d510fee2e683fa8d6f2d7c2e8818906f11a8e29d81ac885f0e441f886fc801f2d9c2e7800e81032d6409b86a280ef01dc04081c882532d6424f812885cb299453386e113f2283c50a82e50d6e10ba3a0c3b1060510be557842e8e7f125c23c41e796ae33c40f3473d9d92019239dc60d12ba2da239cc15f021106167af81bf1e0a13cc250818483bb067425541a38346077239bc45f03f51b660f481f2861319dc759423f847e02ea0fac333061107960f281f48753175436c4005800a0ea2346cd190d1a345a206cbe108191cd60bb81ea8def3b240df46cf9a32054c68b4069808a01a2027c71d009d1aee7838f188633284c37089f8800b376c5af8319000a1aea309c6cf1f09138e327824c85fb3e043208f8283f30f541028148830b3bb437b401383f20bf2007c013001e061226ec0b10166184a09dc011001e04ea0f9c4dd03e5062e0c581f285cf137427141ed8316138a0d1c1a303d907960d181e480cb0194173471d80ca3bca0dfc0651de103960df80e48327064c07241e99c2a07a2037cda700dd177e2ef8b5e87fb02fc1fe463f846e18fa33dc67b16d1182641086088b071a6c2c146c98d922d9222cc45916c91bce11c86f28c9b1b8435840bd80221932015c0bd0055108e46c84228b131d842c4450b954a142a02cc1b500b10e3e38e838e8dcb08e437243fd85661b921e1c66f07f9052e68c8d170786052a0f7c1ef071d1bde78c8f010ded1cce7598ec88e5f0de401c82608e47376c37447219546240451a45bf942616fa38fc74709490f0613c83c086432824244832088070b3411c84028e3b370c0f7471b940a24c44fe4719942610244fc471784020e12256c2eb095a3c541c782ed096517ae30785ea8dcb193c1fc43e78dca198201fc331007d088e0c08156800b09e400283e70445025e24f809688b323ec4ea845880b3035402c46c98d42276c30a448d8d922d621e1c0050d1904a60948b5884df37bc6f8826f09190c666ed8df90d760c6432142739bde37c4321827304de0f0a389c1f91ef117ae24b834d0bd50abe15782ac85df08e417742ed9d262d8c75383d305d90c6618c82788e130cd41cc47039c26)) (q (ReplayFast.packedGroup 6 0x2d9c1988b628027370c5ae8b69021e090467886ed09a62d5c05f8d0116b22d9c06280c90a72381c5af8ddb0ba203b40c68187051217dc301846b04c2021c04686cf023a124c6e68de316c6095c009810903c1004e6e18b6907922da40878b5f031a2d9c5ab80c5019214e42e8818708d6021c076860304820a24130808d0bee02fc06680c306f2027c7908b590532019c01c8e070ede374467886ed09a63404367811d09261bec38186770016136c0f980d709d2376c12b842b095605e416e81530c1a3e440b48f711f7a05f47af804f00260cec20789530816034c2df89f91276260c302819880273b9414b8733037e067425d848904023bb4783867905e610dc21484f703fa07c4229801304d612b2027cf5f1f223c847038ef905160bcc13583cb1d3a17b40328415030a013c77286ff081e102c069893b126218120cec9310c1506662f3819882f32da429c80ed0c1a3e4430185f70ba23ef47038a131df21ccc17983c908e601942de828b080a09ac77283cb082a0612087cb5716ce2da406280c90a72080c19a83cf16c5042637684d31b1236442498b571bf21c8c2c986f502960672076cb6904721dca004c00916ae001c5b38555154900261488b6900121304261833516ad039e6cd8d9d0fe21fdc5ba4009801203345ab400996ae0a7c14982c916ca1df45b3868b0186034c5b18099052a0a44328833b150e0ee449c893b16d2002414d80c9017e03145ac88c905aa058407682bd09521c9c3308109092a1a9430482dd041a2d7c087816906ae05e418a82010706142c07342bd81a62d8c49c8a87157e0d6451a8a4d148e29945338315057a108c0fa873907490b564648abf0efa0452164c295053e0a441748b5e8527001c5ab429196ae02fc5ac864d16b90a2e24884470881092e49c82e482cf0ba45af400980122d9c0038b56828f08040eb413196be175428d4009957e2d5c064800916d20f0c062812186660362074c9310bc503665528290814b2a94164405f84960c4c1a4400987860a5414580c30aca017c0b880e9014a00242ef84df08c10026061828b052a0f0c2b2805f02e21d1c07480a516b200244648b5f0efa2afc25a83670ac20d0416e80530f522d8c342827b0a8e24dc4fc84ed028e04c40908b57000e118458182df0c361ddc0b3851907660c0a052cb5911922d7c3a38abf0efa292406c858f014903661b3834101b209ec2b185510a4203b429140e98a36177c2c780a58d222d7202fcabf0786084414a828b014a18e402f84df09c2146a02fc45d0bbe017c068807500e218dc5b140a5814a001c5ab40a58efa2afc1e182d501862d5c06480c5014a0ccc5528a9b126e24e414980e915e22d72074c2fb05c902965ac800911921df432e80a50b8a24dc550829301d1039e0b080e704021aa22b2c0cd16ad158e330814d153628ac13a43c396ae0f0c06180bf16b22d7435843c3853e030c5b483c307b60f245b280d3126e24e45ab80bf16b22d7446486d70ac5151e49d834f151d0f0e10b8b5e81d328b40748b590aa217341e144bf96ba2bc455287491156197a0d7c8a7035d0ba65b4821717b60ba224dc3290a8d0e1618a838484232d745ab80cd017e2d6450980c30f0e27cc49c89370f0a2d9c0648b5f097e0a7c14a86d70aca08445ab80cd0f0a2d9c05f8b591426030c3c389f3126e24e436b85650e162d7c25f829f052a1754174421196ca08440af849a8f0f2d7c25f829f052a25a41f24785800e2d5a210c42116d11dfe55f87508ee72da42e882e886d32d74405836887570eac3b9477795722a7454b473396c63a9c06b8732897f2d743bb880b100e20245b4877f0f0a12fc25e833516ad1e165b386610cb91dfe3bb880b16d2130c260833516ad1dee398879e8eef2d5c05f8b591192030c2a942f185e22d623a7c74f16d11ade37a814a8cbb1df455f8a8e8a7b201c29e45d3901219820d7c8bd035d13e65ae88ab0cb903d607a84f909fe174a337c6b716bd11be237848b08ed15762ae866e8ee70c4c1c243b796ce153c25b83b6864b0f241258444803f007c0108b63069e0804192854f039119be3218b5f00061bd40ab4009958e0022110c66f0fc60882383c70706391dbe0c986ed09a50136064803100991dae3b5876d926e2a623b5c3a1152d0fee30183fa8c4f24dc49c8626814b2afc54b40a3814a028c1ee83fa8ed306d417a431d8ece169c18e4305860a000c19f476592a61c6a3afc74f16d11d761e484168e9f2bc41eb44a3956215fa1f6c4a307d91d263988aa5024d040622d808501f503fe5ab80ff020200f41af4705813e09722f8c5f102ad193e55281fe8733193c1cc465f847e1cc408d868e88432c5432f8c170841103617582f31e290d0e5b4840d068518f64ab863c8aab1df42aa46998ece1552203c6990d4a101a371cb670662132236ec66d0a9e1a1a368c457062a0dfa31acb65016a0304114895708b5129e1a784a681cb03946cd8193032a35d45dc8d9c8bb72d8c1d9894e88cf2d9c2ed8b2683732d5c01e81b8861b0c34233404d80220132315cb6716be060431a806b0aed16fe4a985be8bc3178431546af869e1d7a351c34f0d4518863828b6488db12fc11e862085d32da4174846c87af2da42138c2f082d01fe1eb807e86df0f841b7427592e209d219fc33f1e190aa611c82a88cbf) (ReplayFast.packedGroup 6 0xa461558bb7054d033e2eb80ce84f30cc42ec849f0d9906fe0df8ea71d5d09d629c86e284d701340a4402396b2026c01141b396b2012c0d942698cae22ac151402d839a00b2131cb63075a12441d3418b94961c42037c18b0dfa01bc34a81088327370c0c98ddb06f509860ac85510b3508fe17583051e2905de37e821502ed08f625c832b07ed08be5b3854f0891025e2e78331012d04d611e813484070c5405e41f387d6169a047c2c704d2023c12f41ed96d2183407641e782120dea0bbc1770dfa01bc34a8734831f06b4068400b8016063c26d86fb03cd06fe76581be83d33b2c38e40659d96019209bc677026d078633b8eb483bf19d409b41a99bf607a20c9cdfb03c103960728dd2831f064c6e9400b8326002a0c5c6ed072105f637684d282ef05dc1c841558c22055439f40a38be22d8a00ac015045d027604e80a282a72d7c04d862480e31b6c038413d85422d5a067c2d707d901361a8804c80eb1b2c5b4405f890e054a024c32300bd00ce5af8b6300ea00cc08e8e9312620124680817716b209ac32686310b5a0d3c09e866d16ce0324062865b065e1b8c19a4075806604747498931009234040bb8b5916ca257450280cf04d6193409e4033823a3a4c01c804916b20474749818f16c606a40af811d1d2601245ac81df16ca063c03d86830a4a14b4680817709a6064c24d833502fa01d40198e071b12364424982931ba6062c38186fa835309ec15c418f823a3a4c0248b590c1a18444988477128e042c0f6811d1d2624c4308804916b211dc4a085250a3e000413a818f03520cd42d684c8835301243068bb71a0205dc0be8e0700ea0acc0d48af1082d07b634d8af1082d077e308873b0d3d06a626981930bde0a546c4818b1b221c0c24981ec82fb2d64326413d80ea038e15980e280eb381c26981931aea10bc1498dd303161c0c37d4049809201d409e817d035235d40ef842e82fb03440248075023a3a4c13580bf032a35d415981b7054a2d7a09ec17d1c0e0a4c6e9818b0e061bea03ac64d1a0605dc2698193023a3a4c1358b5f1bb60a5403a81b70386034409e4075859a22ac4058049023a3a4c5788731017e0ddc11f8369010a07cc159807483e70ab411c841f16ca12243988ab10ec622ac2cf877b0fc61b0a09ec43f1ba61bec37486d880930474749826b15622bc439880bf03e625744b8897316ca15d42448049115609fc2f0821101f501265af811d1d2609ac6e1804915e207cc04d895d16ca01ec166897112e6080c6e18e07017e04f4681817709a6064c1308dd103161c0c37d80d100a22d8a101cb6706aa080c0a441f38c1a02fc1ec870b04762d7c6ed8e07059a17d46e18d75032a064c1308dd10dda062c6f3842f0c3a1c0a0f3c703031501d66e182630c9a340c0bb84d30326374426d83f11aea10bc37d81f303d21c8c0f382788093381c0248d890dda039426982611ba2034403a818a84d71d9c5558931152107b66e986fa835b05dc269411d823a06540c9800b1b86374426d82e70df61bb4217411d96c604741a7893b0381047637684d30326002c14c8b6303da00246ba826b023a14ec0d681ed16be0a445ae41ad96d218340d68333048614bc5af429981a2374c26d82e70df50a5600584db1b863742149c00b1ba6136a148cb630c9a1d1208ec1ed0dda134c0c9800b16ba370c4558dd109b60b9c37d811d0dc2185c40388090cc2070208ec49309a62d64681813f19e204720f6c6ed09a6064c0058e0703da136c6e18dd085130f1c24d42618016098426d426b8dda134c0c9800b06a200340268d891b22124c6e984db05ce1bea130cdc31ba108c63308a9a845f14e42a24021845e08c44fe401b8042006a028cb5900a2123212bc8a710fa11a211ac95d07c902065ac80bf059a0202108c03d00761e52107c4af16d107be1e581ef0d7a1ada101c2350c8907c6329868316d107ae36b84f8833b183425b85b483332d7c11c418d96ce0cac12b4033829200cc2a1418595e20d0a0bec1930dda134a0bcc0090e7d05ce228874282832d9c32d85c08173195c45582a6816b02e405a80b7028629040a0864114f505b618a84a682cf3a9c5b183d309d5006e00d8323064904d65af85d1066d048609c80450269042e3c0893902e5038e0db82a481a336241f880d680eb1bec381407192e6101a02ec33b15e21942004c295053e0174068865106762da40388b57001202fc5ac80c5019205b45b38771154a059c5b280990886232455f8075022a27944ee810b01c60c540fa815f0ea20d6c5ae40d196ae02fc5ac864d16b901c60b68b670aaa2a9202ec16d16ce01745b48b5701920314090405d80ba01c4068833516ad034606884c30d7e057c0b68b67157e152c3a88821049503460b68b67020101d63be8abf1535017602e85df0b1e1a445ae405d84220a540bc8b5f0a3618a402e807501a105e60bc8b590186185c4058b5c82f32d744554121957e04820b6c00716ad005e00b801116d212f410741698d260cfa0a9c2b50bee15040b6413789ca3a9c759410f893e026c194843882131bb40f54091826e024409a4101957e1df431d4005800a078206bcd910df901860308b5e811b2d9417f8a090201021e4b083db08ed017e010801b00bd019e16082cf16e5003e5b3855b001d013e6f38dfc807324c430540138026)))) (q (q (q (ReplayFast.packedGroup 6 0x128400c401d83161aec281834a80333c041ab82ad003200740fe86ff06071be417b81c106960c0a1abcf01055a07f437c8517044e068c0c5834b065e16541e6841880df05f4037805082ef063c0d68176865f3e2c19743559f160e520e0cf8903810d2e7c4832e823f3e4408f42279f22089a121cf9104850a7e7c8838880cb019414f4297852e0a7a192c73d09e10c8e03284f086130fa41df40f981f23bba16dc2db16ad0b1e30a82c68417082c5b4409d8c06027216bc60d0645091e1238b6684cf12dc1c9401595520c22008c0110029027616b809c84cb2ba45828ae6841f12dc2e783c906aa083a035cb670ba2127c198809b088a0c94223844b03020994133806b07ba113a1a1c5d1093e0cc404d8061064905a67c48168807f2d9c1da803e864712dc10f430596ba2d9457e873109b20dcc1a9430196d22ba4582841c85972a7455c8230858f1b4422d408f9f023e0c37f8501011e1cbc2f984d109aa0722120c2cd01aa09020f9c7e10fca07ca162c9650dd5090624c8b5f01360b343638464843f0d3c10f40d581aa2d62101c203029108f677c82f30b01011e7b8804682473d8c0918f750482068c191823c808f1c4c7af8046855f0aac2cb428d8ef21c7a123c5d906ca0fd40c38140833b16dc2e1819c847f019c1578b72841714e43b941e7896610320e2c2f30d7506ce2d28b6281ab03540d941c383021aaa0c4cd89031105be029816e831335d41f881e682eb057430f416982d20c02013cf89004d048e7c4831b047d041e552828c81a32a943b38a96818f0bdc28b831b1ee101460be80d0809b039437d40479f123d8c7ba802785ee1272007c5b91ec63dd47c58241034608f41ca8f8505fe1cdc37f400d96ca020c226841a800300340078b69000224e449b869b004d00060068001001e2da40288b5f008e14942be823b004d011e0068abf0d0d009e3988af1154a28ec0e1874c801b003c006862700a200340078b6912ba2d7c1658af10002105c552873105a60714026400d801e2da457887310e9a0c545528a3b16ce2d8c2ad8b6516be06240138489001a24ec3028047001e2da40068813101e1982023c3d70526109c2dd868301260cc4050400d96c600345b38b5f16ca0004552807b0cb60d12013c931001e2da457887310e9a23dc5b38b5f031201441658b6500022a9451d8b630ab6071402683d70526109c2dd86830662024c05080470416041c01385270589013611d88130c9614942bc4001801e2da4028804d0e622bc45528a3b0e9a05d45af82cb16c6070c11d8813101e192c000812307422afc1184001801e2da45788aa50e6228ec3a681c31026203c330823b16be1d141658a6d062a01d423785df14821dac11885fb0c0e14b42888775074216c426b80010d5e18141c18b65058e01241d680c683872da420b8247024625cc5208a490742093c118417596be05d45b1414f829e114a0dec6b3032d01360078b69038601345798731154a25741698304809b06f45b28b63009a0b1c5af4341862a1cc4578874c860b09543758304867f1d3c3318392866f2da44b4842086671024340426b847a068a007c05116be08e436280cb001d065e36d819681972a9434c400f86662d9c5af82cb16c6003c065826b0cdd0cce11c8b5e842b0cd4016419b83360562037c21500dd0cbe7c8838c8623034c36d8310852b05c414a4301872a0c02195c66506bd05a630c81690c250ca67af841886470e547c282ff0b2a15a2180c1c106010c4e37f814f0c8d0c461d083928613281c45a85fc860b19842bc423f9ee22d9c7c48f8b1f023e0c2ca8f750a0a08fa10ac21501ad0c0e0c581a28603062c0f242eb9ec60baa17fc4c51f0d0bde231851285d7118c7bd42ad9e0e3c6a14fcf0509e50a267828f1a84873eec28e42419f760bda11ecfbb0601089e7de851c83833ef417b418b9f7a0c02050c5df031500561f08014813b028404e402d86ca00b2047c08f16bd063611e8b66826b04d45af4071902601c2026c34b05110036006804c824f0ab45b14119852e13c2065cb67097a063204cc8ff14ee28ca02ec0db0ad604640ac405180ba2d8c3268b5f0012014202ec1c101322d5c02e81c116d22d7c26084c3058e2d8a04ccb6501322d8a02ec05d10162bc4175812680bb070402e8b6501322d8a02ecb6916ae0a7c0e083c901960bfc093805d0482090c1138b63051209aa17fc29f03821a8c5b142eb853e07043518b62853f07043068b690c9a2d7c14f805116c5052e7c08f830b2a14140a541f5862207d20e0cb6316ae2d7c3a286e109fa070440385d285cf125c1a683c48127024c226843c84db0f6c1ef852a834b13fc13681a485bf07c43ae41af901606ba13bc8ad154209da164cb6305c60e7c2f241ef99e204245ab837b03dd049e45587310ad60b2208bc689024e045a164c771154a1cc43a4875282ef36440bb42ab9bb60aaa0d4c3e9035107a607c81e88353376c6f182c903510ab618482ac85bb0fc40c942d584de0f2a0dfce9b037d0aae1f482aa83c30fa41e041bf83c206fa164cdc306f50b1e03d826a857b089c298410596ca04143ac42b592ba2b9a11fc23f1ec50ab61e986f68557378c0c942a78cce1002116c95304590a86121861e85370fc41c74299956216c214acb67089e2f84219418586760612149c54d16d1) (ReplayFast.packedGroup 6 0x32419a8539099101166ed804516be2d8c1ad85d104720b3420180a90bee023a022cdc303b900761598b6500320f4457e8b5f1dc6013c7038b691e4200046c48b591a0602fc16681ad031e05dc12686fb00161e0c381813716c63a9c1e98081024e04647af84a1003a2d7c5b1808107a63a9c5ac82cd16d208e455f831b01d2151c74985970ce6008c7b785d1026204a424f806109ce0114051401d9ee2007200cce07022a35d40ca80011b120fc406b800b01ca1bec3818137009e3c847af8018822b3d7c703800116d2013c0488d01035a063c0058d8902ee1bec38181371e42006677180cb01fe3dc45b18ea71d260f4c0938597003103fe4988114812302fc03c8b6280d31bd4137821b00d1016e5b183e316be175411c80bf059a018402d820d04e2012c048831681ef2aac15380f680b7192c02d837880f32d7c2ea8239059a026c030849f01fe097c09083e300f104766ed8d891aea0b8439a82dc803319cc00c411595460d1207fc0bf059a043c27140f7825a2d92044c5810589008e79081190d76022200ecb6507a23b8c790849f0046038c37f8e930a1e165c1138673003a068a071cb6512a618844cd8764815704e403440199df23b8c00c8b64811312841a5404f96d218340db804f0982130c19a808909122d7c11c87310a4e14a42868767154a09a4108837f062a10d419d82ee81132da402784b716ce13042618335036e18340008b6515fa2d7c11c80e30e622d8c1a78767157e14a42868755154a10d4152828f04d2036c1618211062a0b4435083bb06fe0c1407b81f112be120c31f864902b605ba03cc07908f1013e0278b690c1a2d7c11c82e880d300dc1d88068809f2d8c0278b690c1a2d7c11c80ab16ce1744119847116ce153c11c834f0c1a0edc37183e107c610b4218835b04c6022419a861f06ae0672079caa516ca2bf43b3860d16ce087c5af85d10e6208e41a78953017e0b342fc862b0af602e4327851509b2084406d80f304520b1c04286a101fe169c245836c81571cc45b28afd154a28ec5328a6d14ce2d8c0db8435062a23fc18d8001157e1cb47af876716d22d7c11c8ddb07e20f4c1a7804f12a60f447718e93023a18347038f211b12175410b83e107c610c4212861f0692192c11b855d05a20b34346811504423404678816113861a84116818f02ee0b8413e83211d4e35d437d81a90da6181427585970dce0a6c0558157064619cc17684a10d7612cc0fe85cb05ee0bac0b481c31edd03ae6e18188809f013c5b483c90c1a085c5af404f96d2183402781cd0396083410b8b5e809f2d8c1a78b690c1a013c5b383b70a9e171c19885370a662d7c11c86510c9602241318066809f00043b38ee316ca2d8c1e9834f1df206dc749811d16d218347038f211b122afc7af872d154a2bf4398831b146a28ec109831514ce29b45328b5f1bb608e407785d50c960b44166822103c23404075864302c205dc027870303be13bc2508ea70dce1bdc2c081fd05ee08b417086d30b2e19cc78085cb05d607040f2818b06aa10647b7854f0662294427a82870302051a116cb650d422da43068239046a00ec29d80e30d6a0b1c061837313a227e41a98a150491075639586a6836f06dc5b28b5f16d208e4398860d05d217541e4807b05de130426182450c3e075419a8269128616aa10ac397054200aa0b4c61902d106de4808afd0e622ac451a419d8b1a0a8a0c6c80f0ec20bec0b8817282bf2aac3b38af10e9e1cc411d880f10260a4419585b0828301446c4827d051503a655f80e880d72d641e4849f004601aa08bc69b0c5d029e5b3807b048e00b405381ed15e22a8c13c8b590a9e0cc42ec87670d1e08fc0af825b101e05c416f844f031a050404982150bcd029e0db8239079212dc306835b033a08b42e48535014e0cb2016cb6703da2bc4551827916b2153c19885d900f61d9c15c868f086a0c5447b869b05be024c185802d00f6187c5b381ed15e208e425b860d0992045c19a8268805b0b94213815f05f60cd40a48171005a02820f6cb69096e07b2145c3f1099d09165b4823901c6032433d422d86620a2a096ca05045903be5ac80d5017e0b34283810f048a04b4077863e83bb34040ee43699df20bcc32c423796b202fc06a823685c3063c6c48d7507e21cd426742a996d22bc41f986df0db61d7c40785b085272504251427b9a022d640f783f0847f2da4578873105722ac413d823f0b61045e39885ab1562199c08b401b96be08e424f85d500c2006c0ab424b957e1d9c5b482e115e22a9433f82311026092a11fc8130525064e5b48af1051a2da434d82e48157049c37b81930dce37143ab8e9281532d8c0228740814f029c05580a90552002411f41e18ece2afc3a4811480df01bc072417782ee03920c9c1e103250ab60fe83710559035616680d48697143c162c1fd0df2089c1a5818b03450abe1628b6884d70abc339406586461b0403242438df20bdc121834b04d5069e1b58bef034d0d6e2ac835a86cb232436b855286b70b3c1fd43598dc608321abcb630a920ebc1d343258b2e0c9208fc517065e047a192c1e90ce60c940e28356853f0bcc191411f823e0a7c0d143559f0a0d52192c2f302310c0e7b882f3064a3d7c1b8830286af12840fe8302865307f40f382ad8e26145c11381a303160ca41974019852e)) (q (ReplayFast.packedGroup 6 0xe4a003c017000e07b45af401796ce002c0098abf0dc214f427e88090ea1004e5ac800716c6004c5af8b6900fe005c005877d07aa02fc24488ab01961cc45528211003a180c2fb829d04fe00ac29c8149016203d407e401d954a1cc44558b6900fe08e43be80ed04160ff4133815b0f36036449b86d70f5e1eac2ab83e70aa5005e0038b5900262d8c5b4860d002e083a009cb6701962d8c5ac8b5f000e2da403f8012802f012c09d401396d208e45ac83c90baa035433d40078016005c00380af0dc202cc1b2400780020074561866d00162d9400b8b6300122324370800716be2da400985d10efa005427e88090cc2099c06982e31426283c1ad83310cd6018c37182c9075205c402982710fba00fc193826306ae0aec1068087040205ac018848b0b1a010a00ec00b002e1b8400e80af01660d9200ec00b002e1b8427e88090cc2152a00dc9530631005e00b8b5f16b20b34009800b0efa2da411c801b003a099c17c893b02e22d8c55280d9044a1eac29c802f0eb5007600d87250016201c455801716b202fc0038b5f16d2004c2e8877d04722d9457e8655154a03645b1862b02e21eac108867100fa193c10e883e8037002c5b280170efa0e4c00ccaa515fa1cc416988ab1272198436b848101c220fa00bc00b16b22d7c5b486f30472004c2e884b7000e1df4552875b0fce2d8c1a7854f010202ac31581b2800f032c00580070dc213f415f88090efd001e5b48b5f04721834009801704660f8c30f800b000e174425b847116b20b341fc809b025e0ac4104813504b2022c15e80cf0671004e5b3800b16d22d7c11c8b6516c6002400980190195004e5b38013019500662f488ab157e1df4306852915fa152c3bf83e71012120407083ef063d004e5af8b6500162d9c5b4860d157e08e42ea8219057e152c3aa893903d60532005c0451bb62d7c00c804f1c0e3c840008d89004635d41f887670e622a940ca80d716c63a9c07286fb00160f4c275870300723a4c37380130cae0adc15880db1b86006c00987670c9e1f9c5b1804516ce2da45af8239003202ac1a1401b9a0204742cb81e9003603e413d82ec80370f4c5b3848916d207140fe835b06060d7430c864701be0ec4248814e8027381c0008d89004635d41f8804f0ece00745528019008a004c0148b63008a00640098b690912177409e801a8053340408e819501ae039437d870316c60f4c0058ea709d62da45b383d516be174411c8ddb091201040218029098e00c40bf80550292061c12e40419d4e00e474985970dce2da45b38b6307aa3c84020803116ce2da403d8331029214e430084c880832d8c1e981e9053e3dc45b3848901f608146e181ef05da03e40e281fd06e20ca477280410822104c18184730dfe0d44302401d96c62da400c804500262d7c11c805f056e007202fcb5f16c62d645b480450032004c11c85070bee0072011cb69003201145b3801316c6008c01d82b3036206d40fc402380320114009803b056612240218b5f0032011400982b316d20934160804f154a2d9c01c823916c60f54011860300be01bc5af80010032011400982b316d20934160804f154a1cc43b38b6316ce01a45ac80391ebe3a4c11c83d50046180c1e98e071a0206b40c7800b02ce3a9c02f803b1ee23c8418a80d10eee28d40a28ac315fa2be43778ee500d501be037893b068901be01d8489075618141c3837f02ae17cc0ed81d903020692035cd8902ee063c37d87030dce376c678810304fa05041898005064901a6166807f09c60f545b14045809e032a00dcb5f0136006a011c2b3007608141cc401d96b20b3403540199c0e000400c8051003a36246ba83f102120aaa00ec04f00022d945b48019003a008c67880511c0e0fc41558d89008a340413e8d171a321c545af8ddb02a209cc3698dc30ae501165af800101962d9c552876705662d8c50989530e3601446ed8e07017e0b3412681cf03a20e4c300893b00ee01a43698dc30ae5008e00c8e07000236240118d7507e2065406b81090555008e0008e07009e2d9400c8b69003a02445b183d31a0206b40c7800b1b1205dc37d870302ce3a9c77c8ee31e420fc406580ff05562d9c7b88e930dce1bdc14b8f5f0942008c678827c80473be47908d191a2e052c0a887150a1e07dc044401d9c0e0004681818f1b120fc41558cf1068d00665b2801907a23b8c703801d1aea06540008d8907e2035c00580e50df6013c0848ddb035204dc753812702322d8c1e9806f15fa2a940658f710e623c847af804509423a4c2cb86730d76008c0fe8f811f061be404c812b0a2e157411381a303160cbc20c85cb09660bb41e58dc3031101be703801d1aea06540008d8907e2035c00580e50df600640278b650212376c0d4813715fa33c40658f7107a23b8c5ac8d03027e0a6c5b18ea707a6049c12881190ce61aec5b283d11dc63c8415685cb0966038c176404596ca254c57e8aa3140a043405686210996267c35c8729030500765b2801907a22da4771804f1c0e3c840008d89003a284c3b2817d00a201bc74986fb00161c0c09b81bf02322d8c75383d30b2e19cc35d8f5f008a013c06540459ee2008c1568f811f06172c53b812b0966157417683cb00022d945b18b670662052c5098afd16be1d9c3988aa505a60c4449d84350ce20c540088045018a) (ReplayFast.packedGroup 6 0x166405c401780160d12008cb5f16c6001c005800500062d9c5b28767068208e401c8393127618141a1400d96ce0cc41ac803e8007002c003800100722bc47af8d0116b22d8c1e98f7116ce001470380331e421d9c552873101a21d2421a83930eee3a9c34786710c462b0c18a893b126e0664275869b08f6003415a8b5f0286000c0038aa50d1e002c3b38623072624dc34d8af1001a0ad40a18b5916be00545b3847b000a2d8c0cc80d115861ddc21a87490e62284c2b785850b0605c43d587c30f8e00ac17883ff0186277c35689a106ce1c140ac82c1059e067c141816508aa004406e877b063a15040e8874b04d216642bb401192760c5449e894d0705000e233833106b60044594826307360df40dd8003066212241e486050126008a001cee30006005c247802d018a032413a8334805b1a6c5b3802d0b3215b41cc874b02ba160c53d402d8cd60c3c0b8850109f61614033815d09c5005e01d82b3002214fc1bf854103b607442368709066a1664126830f0a02019a001c3311df23a4c753818f1b12013438186e7002a034456187670eee050c3778ddb154a188c338873107a635d408e87350b2e07a403284a10ce6005c78081fd0df200b400183b10c0a176c193848b0372071c18e828500560b64124402d805a117c05a81f6805b0fc46c485cb0832047c01682fe805716a40cd400d96be001c578800b0ece0e4c49b8039086a2d8c18a893b16ca12243028aa50c461a6c00286710d1e2d9c19883c90056003408b85e7052a093a016c1fb006e12c2015cb6509120cc41e4800d0047179c05080490445002e5b38005000e18345b1834f0a9e00ac5798aa5050210d434783150d5e008c1db836f06621404131802d16ce001c0028b63154a1a3c1db850102e605c40158af3086a0c541b782810d5e1d542a784b716be1b8c19a834f000e00142a7833104c60dbc39887670c1a08e41ad856d090a163419c800b054a1a6c0ba8584805b2d6410a8097013a187c2c6867c8047001c5b3800516c600ac14084b716be008c55287310d2e0634018402396b203cc1ea802280572d9c0028b6316ca0f54015800516ce2d8c0038aa50d1e2bc421a8b65068212243b3854f069e12dc1e48173076e0cc4031800d02e2190410085e7094a01c40eb860511ee0c32015cb5916be008e05f860d00fe187c2bd400f8236036c0b0803500550016125800f000a189c1a28aa4800b001c002800f003f00e45788767086a2a943a4839301a21a3c3118044801f003c01d800715e214ec011895d0c4e007c5ac847716c60eec18a843480472d94007800516c62d7c053834f000e18cc1a0400f800e2bc40028767086a2a943a4868f00961d9c5528b67000e2d8c300800506620d3c007849f0392008c5b2895d04a601d411d8b5f0bbe01840a9809b0402015c21d400f800e2a943478b59001e257412a8627055e005403a8477020e050c5008ac305760102007c001000e2d8c1a783d300663a9c2758af1086a0c547af80051df2381c7908b651dca122417984ef0942003c0168b5e801f2d8c30283f11b1235d40ca80d701ca340439a83090e063a9c74986e70dee08f40fe8f710df2031c5ac8b671df2376c08e85970ce63c041b4800f008e12c40a5837505d9012e1c9803901a2188c3138045926e2b0c34d8669084e241c0a1838b08cd008e5b18b6704f22d7a00fc25304761bc45af40179df20a2478083f104d5002e08582b9094d00160038e07006600046c48969066e3dc40118b651dc62bcc5af8ddb00160acc01d8f5f0e9e107418080170476189c6788b1116b201441a380bf0de20134145860b068a1c0c0028e93026e2d8c75383d30102007c7c182fd1456270c046401f9b12340c0c7804d0e060f4479086e70dee0464250824303fa26c435d89fd0ce633c45038a010b2e0d1c07382aa802f284c34b896916ca0954579874f083a1a6c31384dd11f21a144ce808c8017001c0118b651bb62d7c4b4825507a22bcc77183371ee22d9c70380331e4200046c48d7507e21d9c0ca810901ae0aac02681a9026e3d7c005874f154a1cc419f8e930476189c3a4875519e22d8c753834f037e0ccc1e9859702322d6468180810ce6128409f80bf059a007c00b86bb0a1e0a446e1855d03fa195c0c881d30df2036c2e5812280831d9c55287310596009e124879a8047001c5b1874f0476203c4098b5f0cc2008c013800712d20d3c3788b5908ee0a4c3198340804f0d145524023800e1d3c40788130cc225a45af8af1083a177c11d8b6309120cdc5b3876706822a9436e833f069e01147038007000236246ba819507e2035c026870316c60f4c0198ea709d61d9c19f834f154a1cc41a0874f101e204c3308ddb16be3d7c24483371ee22d9c790869714260aa401886851d26181477286e70046042437b82ab0b2e19cc14f81c5094207f437c80270832079c1768041003e03ac16a404596b2020405f82cd02be0a4430280290366143431540419aea370c13d403786ea0bb2018c1bd09ad00be0e681cb03ea187a015cb670aee08bc0c08474805315fc0b6835e80471bfc30c80830fc61e640ff82da803b021416d40138572004a00bcb6515e60bf437f86a1138618d401b83b106420e12009c73116ca2bcc086829880170a045b240078016004c00386e109fa201c40486610efa))) (q (q (ReplayFast.packedGroup 5 0x2bcc1a6847f0e7e0f7c5b385d90662125c3b3854f00060024552873104da1c2c47f823b004a28ec0028269001d002e55581e280131cc43a6400796ca2bcc07b4005954a000423f8767019a14a428680290545000e1b0815480030004003800516ca000c1468abf0032152a002c001000604045b1834f0912000c00380010efa17fc1a08567097d000e003800110162d9c00182b316c600240028af312ba0044005833102261c3c04b8b5f0c52043c2ce86e48017000c5b1801100b2001c00080050016257457980090efa2d9c405870f04ee2b9c3bb8b5f059a08e40068015002e168c29c80bb012a03c40994017802a122c244800716be2d8c000877d000a09dc4ae8af310162b9c001800b0eee0034040870f04722d9c23d80110c56202c579895d1156029403987310e9219b449d8019020a06cc2c4817a802b001c000800510161c3c5af823900220b344ae8af315ce2c441328b6708f6000c159803b16c6002c3be8777007209dc02c80090b0e005429c815d012a081c31284a50cc2095c010401580861df45b3862b0402005449d8381004500561a28aa4801b06bc0064011800e00045ac864c801b006c500828280172d9c40582d70e1d0016003800116ca000c159864d0bc20ef45ac4003800e00043b184be80032d8c000800700060a345788abf000a1d9c0658731154a041c3068231127224dc0cc815d12e6204c08b862d16be177c07781a700e2002c3068001005e13340f0400b96ca065c130809f0fc608842af83068007001400180bf001a2d8c03c8aa5000e005449c89370d3600145b18199127600442458003001a0164159848916ca257457980bf00162d9c31e847b16be0b34201824d0b3a16643c181b10c5619c400b84a50e1a081c10140178e321984040815d040205240e4806d017900560058344801b2a943b3800b00062d8c00a849f16ce0cc400285cf012e0e4c338893b067a14e40068b5e802b00442448b65002a1d9c003895d15e6122c2478003017e2d8c0058b67000a2a941c9877701a21cc43118b5f126e2b0c34d82650c7a005c34e85850f56193c28383a30c06166407a8700802f2d9422b8125137a07cc0134011954a2d7c0018b6316ce0014003802b000602fc00282cd00220acc1268783000e100c2cc803b16ce17445b18017033224ec00586710c56008a015c6d50662127c04d859d00b5008e2ee8043036500463b38003059a00145b385d1000e005c49c89370d362d8c0cc89311276004457980bf00161cc4068867100461cc400387670d3602fc002856f0b0a05c43d583790c9e15c4088858a804702042848435062a18140d9805d0c56) (ReplayFast.packedGroup 3 0x4066859115e22d942d986c308fa1a6c00e85a0800f00041a6847f0e561f7c0b18767019a1d34552864f062a075401e80430e2d000e5b180010bd600045b1800f16ca000c55f8627020d000e5b38b6300022d7c2ec800315560034003800f16ca2bcc004895d07b6004a004cb6316ce2d7c001800d0002003c00380110011004e2d786c908b21c1a008cb6512ba0954009400f873a08aa006c00116d20f6c11c81850e621c845b2822b00f60d8c105400780062d8c000839d0456001a001cb5f16c61d9c00080cd0bd60b9c5b28003000900265af833104822d62002c6270725000e00080cd16c60b9c5b285eb16d2)) (q (ReplayFast.packedGroup 2 0xcfc00f40038002000c2f58b6280072d7c5b4800300121a0c38540038002000c17a8769036206ac003400996c600041a6847f02f1001e00080cd16c60d3423f873e80072d8c00187df000e002c00080090bd62da2003c00716d200042f58b62800f000c5b18af1000d0026332876703422aac39580c1016e) (ReplayFast.packedGroup 1 0x5ae8b57000a2afc00080030c1e18442e28193154a1db2002c7670002000c30780070c220012003c0010006183c5b487670c22)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000824080040000040a0001000000000000010008020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000824080040000040a0001000000000000010008020000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000824080040000040a0001000000000000010008020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 87, 100, 156, 173, 175, 182, 206, 219, 226, 229, 235, 250] 0x4000824080040000040a0001000000000000010008020000810000000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
