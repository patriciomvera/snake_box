import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc7d8830e)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc568ab)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd5da4346)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19226444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb7d68236)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f478881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xee5d5254)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xea1941a825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x122814)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043e841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc6d8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x112a23)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe75c738c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcbd9031e)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x104a07) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be35c678c7)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1458da))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x128820)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xde1ac33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd9dac248)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1121df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbcd722e2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf1ddc256)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x123816)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4781f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeadce252)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdfdb824c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc4581300)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e434859) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc024e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2f45682d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d197) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd7da8248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x85)) (.fork (leaf 0x1c22844f89d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b8a6)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1181ed)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd1d9c244)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3546685d)) (.fork (leaf 0x20220438841) (leaf 0x1378be))) (.fork (.fork (leaf 0x105145) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1298a2)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12681c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf7de825a)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b435865) (leaf 0x130830))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a452889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c54869)) (.fork (leaf 0x1a626c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xcdd94242)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be36c678cb)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5388)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc588af) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1b22644a889) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c4568a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd4da2342)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb5d64234)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e25c4781f) (leaf 0x148860))) (.fork (.fork (leaf 0xea19431845) (leaf 0xecdd2254)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc658523e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfb5ef3dc)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c66891)) (.fork (leaf 0xde1b43582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x106a0b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2ec578ab)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023c4748b1)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x124818)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4e891) (leaf 0x149862))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeedd63aa)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43282d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd0d9a244)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043c861) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc838e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629451883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12d8aa)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c234466891)) (.fork (leaf 0xe21b435865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a473869)) (.fork (leaf 0x13625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43683d) (leaf 0x115623444))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c6b8c7)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe5dc4250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12589a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x6a054)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12c828)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b4558a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a824)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17e2ec4f89b)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b924c)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11f80e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x19222424809)) (.fork (leaf 0x10e1a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c234467851)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe45c124e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x13225c4a889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd8daa248)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19626c45883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbbd702de)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x87)) (.fork (leaf 0x1822844f891) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf0dda256)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b45582b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd259d338)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2844f88f) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe9dcc252)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de39c71867)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc357f2fc)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x18620c21803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf8dea25a)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3282d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xda19416825)) (.fork (leaf 0x1d22c454889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1111e9)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xced96242)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2022043f841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe6dc638a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda19426845)) (.fork (leaf 0x1622b45282d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4768e9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd55a3344)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x101147) (leaf 0xb6d66234)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc78881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xeddd4254)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c578a7)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc758723e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc8589310)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2ec568ab)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea35462895)) (.fork (leaf 0x1021c434831) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2c45682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x139842))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda19422825) (leaf 0xee5d53a8)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x122894)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043c871) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1ee3cc738e3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe7dc8250)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2744680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12d82a)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021f43a85d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c678c7)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1288a0)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12581a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x6704e)) (.fork (leaf 0x1c22844e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf25dd256)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc5582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2644b893) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x123896)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb4561234)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x10615d) (leaf 0xdfdb836e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc4d82302)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x15222414809)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc037e)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x111197) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd85a9248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba56d236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7)) (.fork (leaf 0x14227c4e821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf05d9256)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc35867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd1d9c336)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220430841) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe95cb252)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdedb624c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc357f23c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x14620c11803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf85e925a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e234466851)) (.fork (leaf 0xda1ac3284d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x7a0d416825)) (.fork (leaf 0x1722c454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xce595242)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043f879) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbf57723a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xf45e1258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x20230440841)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15224444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb6565234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xed5d3254)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2dc578a7)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba372)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce31c53867)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc6d8623e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe35bf37c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2b44682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4688b1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x124898)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623445883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x5)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12b826)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1121ed)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd159b244)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x13783e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb155b2b4)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2844f897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x129822)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b3364)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d239c71867)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11e88c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11620c05803)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf75e725a)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43582d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1422741081d)) (.fork (leaf 0x1722a452889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c64869)) (.fork (leaf 0x1a625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcd593242)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1a233c668cb)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe65c5250)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2744688b) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x72064)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12c8a8)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x1da2b45582d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd4da2246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12a8a4)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f636c5d89b)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe05b9370)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11f88e)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1171a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfb5ef25c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102a03) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba354668c5)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422744a81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe45c1380)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd95ab248)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1962ac45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbc5712e0)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5602c)) (.fork (leaf 0x1c22844f891) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf15db256)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3582f) (leaf 0x131832))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xea5cd252)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf95eb25a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b435865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x15a29416825)) (.fork (leaf 0x1d22e454889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xcf597242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2022043e879) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c7250)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3345688d)) (.fork (leaf 0x15e29c4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde19c2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2c45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4246)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15226444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xeddd43a6)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc758730c)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfc5f125c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 17 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2762283c39d08bd140e45788bb13c90c56432850286270c4c18a83408a0b1354425850390d20daa280c60511be17a227fc66f14fa19a227ec10902160d4a27dca370d9113a623d845289cf2084412834689cb114c270c30f061a0d0226fc9d10466289411744db874e275a26cc7f713a513564ea884705d6212a267ce631ce510162028cce899b101466644cb880a332a264c4051991131e2028cc687630ec45f044c587622f7a261c3b117b913061d88bda897f0ec45ec43b987722f4a25ec3b917a112ee1dc8bce89730ee45e644b787722f2a1ddc3bb176512d61dd8bb089670eec5d744b187762eb2257c3bb175512b60058ba2895711345a744a9889a2d32253c44d169512962268b4889470784594443f887e2c62250c43f162d11062208b0a88e3110458443c195f611c41e08aec893f11c4574449d939217ca15dc9cb0575018e4e580628937264c3ca88fc892b02641c580fa892720a4418838106a912363378a650cd9122e1848340891317fc33642b793a610cc15b82e6890f17342e789e48887338467182b98f2e0ae44e944059986000466243dd902a20644f2402d81f600b408043c396422c8c1dec52f13a90eee5d3837b17510ee65e3860b17910ec65ea838917ad03de5c98b91142e2da207ac0f516f9002e0058b8d16fa078c00583d1089a2e3407b8b3f169e2d84005844d03c22e3407b8b8f16ea2ddc5b48b5d169a121c59d41e396a628545aa40f796fa2cc45048b328017122407b844d16a20f445a18443165e10fc58f81e307720eec1de83c30762002c7388e6f155d002e0058abc87630ec456543c387ba2b521dec3c315c50eee1de8af287730ee458141e3880a2c4207bc44d07a2078421f844116ca2d9c5a98b55169e2cfc5a08b3116562c6458580f707820eec5758aed15ce2b6c0f18ad881ef2bec07b8af4891311341e881e116f22dec5b4847516c22d3c5a0848796522c845018b2288eb2da45a98a1116a911c62388ad706ee2b62238c3bb15b511365a28387168d0f460f0844316590786226847107a20f041dd8afd15fe2bdc5758aed15ce2b6c0f08ad888e31104586444d887e2c6a221c443088210145874443887e2c72220cb0500062c1a21fcb1306f22c52202c3b907a22c021dcc3bd07722bc21dec3c3077a2b821e1c3dd07862b4a1eec3dd080a39bc7368aac880b002c55d43dd87622b221e8c3b907822bba1dcc3bd07722b7a1dec3c3077a2b421e1c3c307a239b47358aaa87a3002c55c43c387622b1a1e0c3b907762b721dcc3bd07722b3a1dec3bd078239ac7348aa88783002c55b43bd87622b121ddc3b9159a0eec1de8e671cca2a921dec00b15650eee1d88ac087730ee41dd8e691cce2a9a1ddc00b15690ee656183b193962afa005c9c7156100260048a5900150e5e0048a5700150e560048a5500150e3e0048a5300150e360048a4b0015001e0048a3b0015001600289f5000d0e2600289f3000d0e1e00289f1000d000e00289ef000d000600089ed00050dee00089eb00050de600089e900050dde00089e700050dae4e689c913c10d4e4e589c713bd0d1e4e489cd13b90d064e389cb13b50cce00589bf00110cc64db800a865f251c005432d928a002a195c94300150ca64a0800a864b24fc0054323927a002a190c8d500150c06469800a85fb1eac00342fb8f52001a17bc7a7000d0bc63d2800685d71e8c00342e58f42001a171c79f000d0b6e3ce800685ab1e6c00342d38f32001a168c76f00150b3e30f8006859b187400342cb8c36001a164c619000d0b1e30a8006858b184c00342c38c22001a160c60f000d0afe2af800685471574003429b8ab2001a14cc557000d0a5e2aa8006852b154c00342938aa2001a147c54f000d0a0e2a6800684fb145c00142758a2a000a12ac5110005094e2868006849f1424003424b8a0e001a122c505000d090e2818006846b1404003422389fe001a10cc4fd000d082e27d800683e7132c00141f18992000a0f1c4c700050786262800283bf001c26180048363001c2608004835b001c25f80048357001c25e80048337001c25d80048317001c25c800482ff000c25b800082f7000c25a800082ef000c259800082cb000c258800082c7000c257800082c3000c256800082bf0024254800a82bb0024253800a82b70024250800a82b3002424e800a82af12540044155892600220a9c48b001105462438008829b11040044131872e0022097c395001104ae167800482530b3400241278596001206dc2c9000903461638004815f0b1400240ad85860012055c2bf000902a614d8000814f0a5400040a585260002051c161000902860af8004813f0574002409d82b6001203fc159000901f60ab800480f70554002407982a6001203bc12b000101d6057800480e702b4002407181560012037c0a9000901b6053800480d70294002406981460012033c0a10009017604f800480af0274002405180ea0012022c073000900de0388004806b01bc002403180d60012016c069000900ae0338004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x65e0cb89ce831b06344e747a58326273a0cac195139d17a61bd85e8845b08b44e8422f845e2742115c22b13a10a460038290846308c44e842ef85de274a173c2e713a51e8e4b789d88f4325cc4ec479f801226ea3b6c96b13b112ce4ba89d8894f25c44ec449992da276222ac45513b111061bc851a83c7002424c4025804a00ac02340438086273a05dc4b301762e6c07b8b9117262e742e58b7d17022db42208b530aea2d5205dc76d094e2df40f1876d017611045b78b57094a1c441e184a108e21d0424f8ae513f22b9a0f1cb6916da078c22040bb96a602ec5aa479d83961e6e14082588f331cac542872e831f063c4e7479793b2265435886908f13032406283408efb1cfc296859e86df0dbc44a83588ef326cc1aa47778512016407d4775874a0d02268c3770f6613d4268477190de21dc4f247418e822be2253c4a71709119e2338e368edf119c71a476d894e2e1a1e1c3c316491c463888b348ed305b40b9848a8ecf274404c828904511d8e1028a2104110be669982f91a691b9e63686e718dd1d6e6bf886b1b011bb663686ed18dd1d6601683528ea71a240e1836b0e9b00141a9474b99521d84653474998f631f46368c6f18c228e462c47459a66201c69a474390e22792368c6d113a117861aa8a0f06bd16163ae8728895b15fc394443d887a24dc4e944a981960962251c14f0eaa274223ac97f12f62792226c86710c62792209c9d7054a0fc41e543d192e2208c4ea41eb887605ac20941e983d607a41a043bb8bc227621dcc6090cc90ec643589d486070ddc26841e19056209c1a340f581fe281c08240f39a660c0c69a400b8e861d141d883b9087e2f141dd84a90946002c0f083d1089a2e8c5c88ba516a611d40798b551726161459140f396522d0407a8b53172203cc59840f5969e2cec5a68b6316ea03d45c444a389462d7425680f716e112a625680f709522dd45c5800b17491d160ba8bee8e87300c5f944b582ea2fb221fc4b50e86129c5c5843f09522dda3a1cba1094e2e145be8b9f172628645c844a7887e2dcc5b8847508830f045ac443f8782128c5af43c1894e1d0c3a2843f08821d041e0474587862c9a3a1c711166d1d0657a806115ed1cf665a8007196d1ce6677800519e11c766d783911b5918de4eb8e07083e3822233c6371c66119c71846378c6e276238cce53072e3952255ce5b00123972254c4a316c612ac38883d1167d128e25487190786128a38cc711167505d65f189cf02ea2f92114c22913a11c4e4e886090eaa1b62388cb3101362cca383cb911726176c2ea836a808f138c4e380468e07274430487550a851bee1c383528de70acc14e46db80021b6a367c8090d9d1b6e150829c8dab245c48343f99bde0fe46f846cf90160daa365c82f0a46146a363c52906f220bc29885cc8d8b19a416086bf84a60daa35ec9d50d3a2a74426469d908a2752160c665058219a234dc7650c06199234bc9d10c9e02441a946959afe360443c89d48d27070c0c6469193b225ac54e897289170c14245423384662742233c46713ad116622c89d8815b0cd405683388d1f016c173468d8b8a0daa33dc0cb07060d6233cc1cd039e0d0233bc26f139d19d6211816d081119ce11c813b041119860a782288cb7073c040465993ae10741d183c687e70fc41f983528cab0ed41d983408843105c21089e28ca7204c40e836a8ca3211c4ea464f845208bc03d864d84760d4a325c9350cc919262e989e48c8f21d443d836a8c8b1a0c4f246438406280410344f993ae0fcc09e83cc80c3018427c89d28b6311ec2d844db89b61022320c5dd0bbe279231fc5230b3518f603c83528c771ed41a346399c72120c71d46379c6238cc4c189d48c6b1bcc4f2462d8f16173c315c90b12222792019c033139d0ba617489d28c53307c61a462798da08fc63746259182223a30bc6070c2d188e3c0884c8c430eb421984068c3f213c4ea461d9272184a2a8c3a10aa115563ca89350aa50a8e2aa82a30b31186e4e887650a7a1adc2be461987fe278a30bc9950a1a18564808a931209184e2038a4d0815184670d838f1c39183e3c988fc8c1b37bc6f8891712320daa2fdc36b0f06213a175c2eb13a117ce50280fe8be325bc546897485d7182417545ef9aae35a22f5cdb9071a36ea2f1ce3d0bc5179e18383548bcb1b6c4e845ad8b5a391a2f1c5ad1c89178622e8a3308a50bc617882fb0fa9173e47f8aa31205155614d855506d515f62be89d08b9b158c28d45bb83a211622aac55505ee1f522b8c99d0ae1155614d85548b6b37bc1fa8df08b671fec53287f88b63074422f45af8fae2a5c3ea45ad9c820e5472145a78c1223f22c4c6bb0d720d1a2c3c50d12d515f64ca85718c121b422adc8390ab515b63968a8d0e65157e35b86b5068d157652383568ab720dc1a345599002200c4f242eb93a2265449a86d10d6e1ad428683470f2223f2151c2a30a160dac17587d48aa327640e885508aaf229c4ea455585d60daa2a9c9d30fe62a5c3f845058a0a27522a8c46508b5153e286849a8a9b1d74396454393a21ac44ca86d08a5f274c1768a4105d10bb617689d28a3b1ac44ec41438286275a28cc3a1074e126c4ec445788ae276228bc7810fad14564c0896c8a27181433245118fea2a4c3fc450d91ba237c1a3450b900a1ffc1b545099326) (ReplayFast.packedGroup 6 0xd1c49983028c03180436c4943887a102a0c0c1810306122a4a0c3a712611bbe4ec847b07751ba628586ef0dd124fe31981710e5124f629b85c30b8124ee49a83b8926f135c18146778cee097c39748f593a208e40a388f4926718c43178346926318cc204492382da0d02490c38101720d8213fc27f04b1247e24b87cd05aa1b1231fc309017a18fa46bc78911ad247629485c30b3d244e1b5850b0f161f42488c16b139d243620d88ec8daf179453f86d6921711ec241876c91eb27441188a0b046523b62048a2b08211dd61d1877491d300e405f81690f51079e09e819483cb079c0f2834091c30634513818e91b7065c46cc1b503720d4a46bc38106c118fe04b80850c7d00fe4e7803f03721e9246ac9cf04d604d40c748d389b6106c4eb48cf8aee1102454c8a913a91ba62ac86e90a1523366c58d731ab2358240ac9d5112a1942406cdd31bc513266e48da5099120266c18d92900f35746ba47fb9aba35ba3fccd391a9d110e2218d228fef3434691473d9a1a34a239cc73d0e711fd66398c868fe731cc64647f18c2231723b5cc4718b91d4e6238c62897f12fc61a417582ea30423a5cbf718211d060ba8c0a8e332fdc60544c7898e20346b844c7898e20246af44c78972201c6a844b989421fec69d44a188861d2c69244438886128425c84c719b1110e2218d0e89431c6425087f9193d1c6631b87f7191118de30b87f518e9185e30887f318bd184630887f11891184625f8741186d12fe25b84bf184112de0ba84b7181905d6257817517f100be1bb805b005d17de1c888ce8beb1a040df87528a9705dc0b1861689231dac2fb448f93422472242c9a10a950e4e4da85f480cb0e4c03242a9890a0aa20e4c49103910126247804887830f0440a447187822e042388719173112be1e084af0c6e2e0a233c61108cd204630888108e3b1c7440848c59bda37ea452cdeb1bf5225e6f68df8912337ac6fc488d9b9e377a445cdcf1bb922066ce84cc90ff35f46c7487d9af6363a432cd7d1b19213e6bd8d8c909b355c6b5484b9a5e3512424cd311a89211e6988d46908b130c68c44059926101241dcc95080920de6358c7e906331a463f482b98d6320240ecc3f18a5002e0058c2c9033002c6154815970212ba1e0c81507822d6a40acb5716dd12ae72584aa898b392425544bd9c96393a25ace491c9d02ee05d8c14893f02ec609400b8176002c60b443f893e2fea05dc815096a131425e80bb087e2f0a40ac49f1801204e24f8bfc8957393425545ad9c7e16b2233ce2f08cd204671684668edf38ac3b7480f9c521dba308ce050c211c7670186108e233804388450f9bfe143a266cdab0999132e6d484ca8bd7369c2f5871d1b6517ae2f58dbe901b356c404cd4d100f34dc3fdcd210e97110c68544c399be130a260ccdd098112ee66d84ba8e73335c25c4443898e1d2c39c8cd50886339239cc73919e51d2e67e8cfe880b329420244b1994612c2252cca109491cf664e84a0898f1fe4263873d19361d2c655473d8e7a32e23fccc850fef31c43facc5b0fe731143f8cc330e83307425fcc09096f05d45fa44af972e11c20bac71902ea12fc25b8bb9172a12ba0bac17517cd1c665bf863796ae2daa1e1cae70785133e57283c28957133c25587191cb112ae2558e60899f133c31b87191cad18de2558e5e8c23184470c86371c1d18463088e228e231c4470b86371c191c463088e208a1f143c70a86371c15143e3088e1e899b133438e8db6899b17ac6e144cb89961c746da44cb8bd63702264c4c90e3a36c2264c5eb1b79130e26184c9088633b2264c73919f5130e67e8d0689831304261844319d5130e39c8cf8898333f468244bb897613042218ce889831ce467b44bb99fa340a25cc4b90976110c67344bb8e7233d225cccfd1a01101620284b90e9632ca25cc73d198112c626684b10e9632c2258c73d197d129626584a50e9632ba252c73d1979128626484a10e9632b2250c73d1975127e24f84c301762ef425d449f82ea2faa238c471098212e42588bba88e305d45f443c3894a1c441e184a108e2127c3a043a7874e275a275ce11087a384a243c0030d12121c275850e8fdf219c431864506290f46232846d07a1193e32789d089cb276423b84e48e87276423d84e4825b0dec0bc814b02591b566bf8d810d2a1d0a28fc78b0da9146e1bc851f0a3502061bc8085010112b63ae84ac8de7000437947eb86f202cc04980808ee726cc25646cb86f21b2a2b1c3790ac61b2a37ec9cf007e1a4a32dc379012e020231fc3790cb517362b5863e8aab15544e9451986f21732280c39b0a310f2e1bd85008327167453485a28253275c0688129079506464e781911436064a2b0c52b070e1bf443b85608be717cc08145b38b66274a058c3870161116e22d89d888a7114c4ec445d88ba276236cc6d913a11b5e36b89d08da71b4c4e84007800e1dca3bdc0010ef50e561ca89a48f5b00143d644978fe2274a1cbc397092d1f8e42689d48fc321244ea429d80020a722a2c09b139a15122a3c09b139a151a3edc84b13a91f5e001850e871b0e3446d45118a22274a3e8c7fb13a51f3e3f989d28f9b1fd44e943c7878e275a3dcc37b02590e661c683988f570de404047a986ee00ba1e7c3cf13ad0f161e289d68f4f0f2c4eb43c98792275a1e6c3cd13ad))) (q (ReplayFast.packedGroup 6 0x34d2264c809099118ee3db863a949337446ea445b93b21154524845a9587274c46087cd89ee1f324fdc9cf032e27ec0ca4a738e5229cc3984ac185020402100c4e712e901b6100806d040d2afe4e88c570dce2af66308c7693171c44538898a8def37d4388464d84721932376c5ff126a199c542866a8ae315c44e8418598da31bc37686f713c901de03b80290309105620c84148e9331f43a48c5718c12aee4e88281047a11cc04c822e957311c4323836a8cc3274424086608c3337bc6f883f90c312ade04a87aa954b10041a9891715492ad65388dd881d703bc0758200956714a41b545818b0616041a34a7d877a2052506c0fb141a03f231ec195006e18f2480c90714fa2402558c0550be52abe39f852d0b352aae4e7842315550ba617482ed087a0ae447e4aad80060d241a94aab8082063a554c87506d5188e4ea88950c452a9e04d80990e052a96001836a9543026c38142c3858619aa3c9c7930ef5281645c8554846327441188a0504592a4e135820084e709cc1004a8f8ec21d5454789d0952324d424d4a8f813208a2545ca83005a02b41a9494d93a61d1469e45798af22532543c9950ed92a0e084808f020106fe60c8c1b037e070c1a9468d81320cd2087c5c30d1901fe100807f04090436086810f13c52a0615283c494ff01c403581fe8b0f27644ca858693d311944f4454d8afe1532516c38906d5282606585750e6522ae45188ab13c9279e4ea89811411263623e88190ef524be4e9892f100626d217bc9d505ee1f824c1c57313661e62275c9d709d6279a454c5670e65220627588a9145a350c6aa8d3d1319204e27589828e7322a444044c9945a22a4264450f89d6143a2f5c8a90bd5133e26788128c6f0fbc39c44bb87de12ea1e1c4cf078618dc64644c187de1302422c3ef108910fe267843e82eb0f0c26781748177133c05d44a1899e0fbc1e184a088870f0c26783ef08851fc626783c30fe1185e26783c30c2d131e1e183ef099e131a25cc3c3099e0fbc25c8d4e8e830f0c267874094f70f0c2678637190d12fe26783c3097d12de26783c3096d12be26783c3095d03de26783c301ed184626783c30c22318a40ec00b10391c76275871c88cf13ac233471189d61c42446ca2d1119222e516888a899722a426544cd9152367c2664a79945a372a538ca2d1b991e162b5856f068d11f63c289d4870b11f42188385051a078a0a7c14f0f7129b61a0848b056a0cd201bc18f006e0652534c9d5068e29643c0865094cf189c63d4a6586fa0d5207fc38b020203fc04a805b068129864e7826302e2063a52fc79103ad296e3f08a8f0fb52966416882f068d295e05c810094ab274c27b8935092d294e636824918dd292e1a1834b13c516ee4ec847b0b75291e4e889950c121b62521cb930b962e42520c42302e20bd62048a5108150bce17982f513c528fe45c888e94771e141de8650811302243284a37810e08ec1044a2785f2349c6848d10944b34f469f82f91a121fda408c4eb1bd2278446288110e2216b440785e3144d1b4e3698a870da10f063ab86af078120663d787b3068d15761b4849f8aba0d62005c4cf1032127c6038a33144a002a24fc49f001528ce4ee8bf0945b37141d38dc6899f2ed40a18bb687870f0c27184ce87df0fbc4ea4a279ca212aa512c43f017525be4b789d4944715e429e844082df02dc0b78a16943f273c01c841d143b05040c741e790f61a720dac1b503cd28664e984d90582142a171c2e31209285e02d8a1580721ea2508ca670b39283e2e385c913c928264ea87850a5a194217bca690c3d0b9617b82e50fc1013e019804f0f51281e3ee87df09c628040c745198a7a1462501c7951211280620f89d693f300ec3d4446f8586199a171c2e311f91186237846108bd27d60b889f3883a10224f8c37d0bc127be0508352931b354c6b38d77131927b620e89d693d727444ca860085ff0bfc1a949e988f2117a20ac41513c5279e6f488c5130627866fa8df70b6a37846f2477f8efe1dea238cc6d0de231ba1e0c53d0da103de1e080f708e1277e6888d2693bb30640de8c1a93b735fc1a78d808fdf1fbc4e6c38d13c9272e2ff8905059a19b24e4cdd51bc9271e04c80fa854f27543c289c7054d271625a84c4934f0ee430489a6938730643448c1a9383310c62549bf93a217f436c82cb0cd926f60a082009377119422f49b98702040c05684fc8c8f31b437a8c6e857f35fc3238d8085330afc14c87da936f05041e6429b8c3e0a6c32841d78f021dea0eac1d503ae0d024dac9d30f9a2a4426c49ad98321a0460d48a99b4222a46d143ef99a21e1466943ed87de0fb24d3c2230cd9263643f88cd1102366444584cb1319269604d83348c0327443708600934717a41a349a1850a03ea4cdcd771b1126666c48d98932310cc208414d829a278a4c6c8911b9a260c4c5cdd9130f379c6fa4985870617824c1c71d0e2216b440784b50bc613121f6c3ed13c525fe371836a92f7312c63049758a4a11024b9c4f70aa9134e29084408607134c18142cf93a217f437086d8858b0b3c16286d88bf7275428283150a5617ea4b8c4dd0b8a16824b7c31506d61e0c3f1496d82e225ae20e840892cb10740f5494d8a7e1102236c46d13ad252e30588fc9293114c23d89d0817b02f405f8340928f08b4511822e928b) (q (ReplayFast.packedGroup 6 0x276422e8a3508a9284e1c1835486af0d5c509835e96ff0e0c065835492ff1b844bf4b7b811a03f25bcc1370f7100be01d80c9005d2dde01d85f895df050423283c6822709ec0898aee828b05143dc44b98f120d520a8c3810bcd05363d3814d078e05443d344a196d62c1c5a384a10ff2297425c49fb8c4e315a04fc9cf027627ec04f820696eb27641dd81db09c12dce63c8c430ed51fce3f984a496e310a40c74b6f93b220a45754a5d9a3a202468f46398c7238e44cf8e3a8c7318e44e8474998ce1d222d1c59f14ba168a123c249048e0d4a5b6c9d50f062cfa5b5cc2f03a630c2533c42311d91ace4e88c5918ca299a0e9c6b303a62742527c3a71261114e4ec830708f6114a510c6b308b5114e4ec8a4f08a50f3e1e78a210f4d2d9e08e80fc96cb19343b14b6388f626ea5b0cab51bcd248e0b9892296bf1fd431b42ef85e6278c21682ee96bb13d426c4a0b8f16136217dc33b14160cf216ac2d505f624025adcb47139e06fc5638ace96b305045aa4b57874211944db4b5584d628da5a9c1a703292d461c180b906b12d3e1c18b4d81720d725a5c3a1121904b609c812c96930e943c442338c9a08ca257c4af168f2d4c2ba8b54968b3134630876e968713dc46387fc968317ac6954b3f93aa229c296869c936f275c20e89b6953702e41ad49bb87420c1c4dd4a4f949e1162521c3a108b51f864ea869d15361f82257c4af01ee290c5be4b3d874225b259dc9d5112a187a59cc171152b108c20547bd8f7a1f042cd490392062a544824b3786ca0d6259ac17302da0c4a599c9d7054a104c51083ce945b0d2443a8a2c9663273c01e803103191a36240868c965f1cfc3cc4b2d8d4a1e62595c64d040d2ca62528c7719152c9e028803101f92c963408666964727542968b20894b22342524637911a18da258c88d096120ee446883a880b223420244a1911a1282221c88d088512e644684b8964327544c086508ad315a444d888e945b28b41a942ad855a0a72275c4c309d637446ea45f9819201643d442c78bf217a41638670881b0e6c10fc41d0819085610f82150ec501ee03d835284ff097c13f4b1f932a181c1714b1d93b2260441187a2963710ec309451593b220a428a430f93b226cc419876c812b0774187809501012c663ad8d6c938331ec3a486e713812c3e2328477060e076422f49c589e22c124c8c5ff0cfa19b2406c42302e21022160c4f70eba0b023b7c62718ed143e5878930899322346f0875318ee322c2528d111a4e34f46a98d611ae6361456484c31bce23143b587f50c6e1fdc3fc87fb0992375c6f28df70e22119c2d689c50bc61dbc2878df31ba2203217fcdef1be2246455240f39a6634d407982fe8c4326445148620962f06ac0d8896e8a0b14144ea4b15800a0daa559c9d1050208bc03d82288a0b2acc2824b138d622b32588c4f114bd2c3e21189ce847b08f411b89e293ff02344ff45358a6a146a354c6a90d560d1a329cd330ca634d2586c6070bd12c2e185876c961302641c083348baf13742cc45d18ba2175c306488d993209bc64b40bb911a02ec5178c0e817702ec6134a2f9832306c5178c06960f352c1858d48954b37bc5528df0960b15bc49b4b0384be032c0b8879c875f093c1b5414f839a0ebc0a74b01946207fa57fc9cf008609ac0cb4afd887a10cc4824afb86c20db41b289e2959b1d54319872893230eb44c8457b82e602d22a8c55113b111062bb857b068d0b9e4e9805f07060b9a0ddc1bb036e278a038c523088101ae0358071159a02c257cc38100592bde6fa8d771bce362456e8ab495eb2fcc3a589cf184630944ee8c070e311dee3c081e10ef518064e889950d3e18044bf86d895e713dc52f427f839609fa53ccac914e336146c3875b1ada1fea52fc765077128e629485c30b4120de636824718dd116e4ec846508b520ae41b882b18da31bc6328c591472315a445c8951052223a14bc59d052e166a40dc011002e122c159837d06691d66699881b1a6913362458381015a1d62265c4cd099512ee266888a894b129425d488d817630a2265ca711119130e5388dda8983132c6c18d9687df13041f784c31a35285e2608d168bd7130468a44cb8bd629e2067cd9b0995033606680ce8a5f275415f86870d061b52137c26f139d0ba629782e89227244c4e9420182ee08024a4c3a513ad01de0d4807691531d7445441b5836a273a05ac0b5142d1ebe3d78a5e8d4f1a944ec86a70d322522578c6a30a4a233a568c43d082120d602c8ad08af320d42bc4aa588062a9252dca5b13a90f061e089d0873f0e7c18282b50db51d2e267874a95df02340804ad395a62742369c6d313a12bb64c984b295d726042534ae993b2195422a41578812101c0ab842b13c52b9e26e87dc95cb07fc571c141139d2b8620d840895bf0ddc1a34add9b32132a56dc4f70cc9033e067834095b326043d14ad79046276256ac2e306d52b4e14084de8cdf016c08143ab849e086433740c787520eac1a040c38186031c1a049fd820227f408147398e72222a568c0b502d22852567c4b7097e18a44ee8c0693ff04044ff8104959b015c033820495973614564ca791b2a17aa4a3c94713a101c60378075040901ae035807104091ab635786ad068d2b1e5c9811717212b1608785c0933326642654a458e8a274a404cd33148a) (ReplayFast.packedGroup 6 0x20ec1f74405880a0fba422c83b108916b62028844897b16b425e44b58b5a12d2426cb8d10992e565c68d66971f2e346b240bb81762e52258cc910961267e6128b8e8907267c24189d085df0bbc4e94b898ae60c1c5fc4b638ae62fe206ac57501a92d5e60f89d4962f2e244e74b0f83a22d8a55fc1df162d29c61ce8b0e938b18c44e2498d883a275a100c16104011fc60bd817f131902ce5ab89d6812b02cc04a449d82861272252c4a5157d18de53889d487fb1fc431b43fb87f60ff427e46af912a28fa2b8c10d14ad15064e886af0a821d542b84ab182162ac24c8c74f13211fae04287ea8223018408885f296ef11944eb4929973237c2248c46508a90aae155829c8117124449440838116020a13fc16704fd29ee53d863682d305a45bb4c3387fa0fec1a94ab7956e37ba5bdc90f1be1045e08b8b7a8da727444ce87550da51cd63aa86990e6930363b082810e512d1663b87f28c9337bc6f889151be218342e8890f0c9112966068b448497092c0c943c387861292063c465018e1152618c085137b11944de4c2f90d21f8a3fac6290ea51fc63f886270fe930b627886648da718243694c2b877a196a614c19513ee1e9257acaf5171d15862b08558972f34fc5cb4c27860e2f8a611c75514e530366068c7685bf0da416f4ac38a162b0a610cb93023a2e42545c099178a01845454c1f8a5621ec52d4a8b93a60cd454582b90712142c26c4c1d850a09625e9c2510e511f763c187ff0fb9047e5c8811f17a501c60388346982f26044ec4c1586fa179a440c7451101304e12782190ccd30461c480f2981b1b9c62c494d929a18da37dcdef1be2183420184010df52d361c08b4c98170a2407d476f8ede274254dc381153530262618de697f315d41c08354929b08b43fa463996d22fcc5fc8629000a18e2121c2430b3520265cb8809129930166938bee84ef09dc0ea8258884f275c0a0842708d60f1a601cabf0c4e31da1a2cd7f1b020d141a689e296e3273c0208b70974f276423b8ba698031e240a84bff991e12c25fec6990e7e1cba516c34f14592fee6118b8e9573270c55c4bf996d22fcc4e78629111a26b43834bf783aa2ea25fac5f518352fbe69e8b9697db0a2424a45338a66146a3b3c1db03ba0d02115ca310455052e4e881cd02961d9a5f5cb7709152ade5e68df094370e043c48354840b1e2455b42038406286c1024be98c52313215dc0ad066a0ae415d4947928e02b432648178eba2b6a116c6290ed501f603e822c8eb334cc69a8759102e27925f3cabf18ee18a452981be97cb35fc6c089db14592f8e1c080cb06a928b643d8a2c97c31dac5af4bdf9a7a2e5c6b0420f841e084419a4999939e10a416e818e919323245cb44c99aee26642644bdd934e2b525edcbab000a2ae25eccc19183606fc1c38680910335b463289c1191e12c42f58c6118ee21246958c8b1a8212945c68d11109a349c4404abf989a2afa5ebc0050e0d2f5601d818e96e712946268c8b157f315c55f8c6116e51eae64584a48107020c3d54097812e196c056808306a52ace04c8ab297a704844f14bd185660a72583c73f160d2f3e4eb8465028210a406383c695ab272c56a498791222ad44c388129767097c0ec8bb2979b100420183528f5b1e0c3d64bcb8ec21d5454789d1146202641154bc9817215725e3c4ef0cd129c66b18d731ab229c25e2c09914191fe605b82610f39110e22184a10ff22f0e17c8d0895df2bbc4eb415382a6278a1cbc36d072d2f063fb87f885b71e043c942d385b60b4c30f4bbf90d2296a59bc375166d2eee5d189d68f1b1e345dd4bbd849e166228cc55f0a311e1e4c484b2827304e43dc477f8f0e1dfa1e7c3cf13ad2eee48b88fe9773032c0a844e9860e13a25dac6af1769240e2ff89191205090e121859e976f02b43274bb58a8201c2077c0ef01da063a5d9c2850951284e137825f0e6503562b98a1281a703540694bb193b60d4c5d7cd7f06923602512cbf31119232668f89d31a26349c512479f91921e7a069c0d3031d2ab66bf8d8113b62ab415f4bad8a4614620f3c52903cd1a06340868906d50b0e16582c2829f04d40a74bab98da091c6374ba9826a1ee25d3c30707752e961c089c6974705045a3446f859611ba5d0c48b06a92996185882914c90a6626a829906d52e7e4538a6897071684271818e809b2e0c1b54033806601325cec4430ff12e6e10c85989733243c48a89e494c717b41b5493793a6136453187d089e713cc49b4b6b922e0daa407c9a706d5178e40785e296b711b41e34b4788da0f1a583c52d170a063a567c26f04be1caa031c06100c518e65b58b5a89d718e427544c98c722c1c264488d96d62d1c56748118c722042440cb070c722202409c63910251fe658387f887872d1c5b583c2909b2c1c42645ef960e17ba0bacb4702e9110e5a38b6b08851fc65a38b6b0fe1185e5a38b6b0c2d131e5838b6b168e22342634741968e1d0253dcb4716d629ea25fcb4716d612fa25bcb47096d03de5a380f68c532dac314461196d62d1c308481d96d62072005cb6b001630fc62a45ad8c7216b22f1c6390bc52e5e5838d52972b2dac61d4b8f96d630e25c6cb071aa92e2e236846509312e2613381b703292e1e26b84d0970b229c271859a9707274c3c5891314c613625c0c795120d013602687a8946b)))) (q (q (ReplayFast.packedGroup 6 0x27444ec8995087a1ac44eb841d14562e8c4d98c7d17d606746218c4f1056315c632843b13a61d146848d91135226bc0a08b171ba237f468e8439085e38944ee8d6d009e07c44e789d7083a28ac26d404f8f461ebc2368b47078a0e9428f80cd190616b4425815316d2229c257874b17f6312c4e08bff0bd634ac6a0884d0f120e041aa8d5909162e3c1bb804f1aee21fc39c819f080624645e681a317620e1c5be818506d6142c2b3810f116e25c4420838c83472fcc21f80bb0016313c41585ad139e100c48c840117621c1c5d5888d0991067e4e889d9132a274c6f086b11c4a37c4482854b05a60d1c3c28c6f0d9a1b2a0a9c3a5139e05041358a1f017a2cdc3ba849f010a0db40a981fe819b273c20e814113a210d44ca843b13a628ac358888104be1c34393871b019a06e40cf81a3031e09640ea837711d22e141de852303fe0d1c2a586070802091c36c41859bc2315c4e88c4b138231845ff85eb1a5635045c78d771b122b742758ab51592379c6c288c51ae6204c6b08df517de37c4693890f1a220614594419d93b2273c4e881f1132a1ac44eb841d174626cc5158141162e10e44c081fd0f4609ac50f83a7032a109c1e3814d033a07e41ba8365175202f4245835a97d707c44e889d913ae273c20e8ba3136628ac63e890d074a28ac4e78beb14352dbe4ec89b316dd2fe66a0884c934b2d7c3738bf89273273c20e8881939e097c64542d39a3a274c62b89d11a1222020f8c1f113a2273c35889d913ae10741d08aee83e3273c4eb841d05a607c441789d907422bba0f8c9cf05a6269449c89d10eaa324c4eb81f113b210741d08aee83e327441dc857d074e14344af81f112da1ca2649c63105a618bc52c89d9139e275c20e83a115dd32461d0896a970f2e1c4e94887939e09ac5554885910e22143944c8f93a218244d38c818da2320436c4bbf93a626b44e18bbe991b274c68e8745178113264e98d1d0e8a212c6958d41109a213c39c84c88afb27444ca86090afa291c4d38c8185263202645c141032929463238a531075269664582d3134a0c5c23b8a510775322e16989a513a21d544b4882f105a258c4998a7305a626944148bb8991303cc1c38652934b0b4c4ec882313a21ac4185875507022692530c9cf083a0504530460f8c6224cc286860e9573310c62b89d1133e25ec55c4c8797b21282591cb230a090be64e98d1f05f23012642c3150d0e113263fc6b10f45020e041834096471e0c17b4a1d84d62872583c38101720d6a2e7c785165d0b4e63889d9139e274459186b113ae10745d18c7f0282265438987550c12150c149843d114e2c1c64083a7129e23743d38c850c6626fc1b58783122e0b4c2e74c8593a218244ec89950eaa1ac438985430526273c4eb841d1746229c5838c81139e275c20e84da9903241417182c506d52c1e3aa860909ba304c4d387210e1216720fec9d913021e8c1d388dd11be0f1c3c281fd160d31fe63889d913a2273c4eb841d174626cc63f80b913a231c44ec89cf13ae10745d1826b143e32043ba830907021de2640c9cf13ae10742044c7f8ed20e042f04ba393b21ac44eb89950f2e129c1d38ba298fb0e8c20449a587ca15f41f189a4971b2df45c64b2394a2273c4eb841d07aa0f3a25ec8a716450e5e2358396895712f42554c75811e040a22fc47b09c2117a0b3c1e902cd18964d9862498e71cfc2b9879a98e3273c4eb83a1083a2bba344c6890ccd2e1e2858b8698d71374609859898d311b44c08a3498c718c4499850d0f5d1b864e887550d321b82264cb8f0991047e08f8b9292e7274c463897285bf274c3ca88c714a90106211804105bd317e27a8b0498bb248c2044c5b85721e545844bbf8a160132407c52b177d11be23786d885a7274430487550db21b44149865105a6148c49989bf101d18962bf8624819f36140674167816e059a31bc637019d30b63ae8c2c98ab285c6954c539b0e033a608cc110ca52e1e27784d88dc327442fe86e1170d29be3aa863109e20ee24d1c9331345179653785e4975305b45d44c2f8a5230ba624c609134e19b433e836a971b315c4e88c43180e2fcc5b484af0e322e32320cb930c822e420a7c16d029d2e3631c876b1719311e02d87a8988b24cc1a384f50eaa0ee2364c69912fe1b22061c25f0185310629986809703182417144c593262e0225ac4b5098930fe352873f130530f62ff88fe8f371a643aa87328187030c3cd4c3b8a461942272c47716ea13925c3c5e514de0b3a33fcb990f0a2e1c1a3467d8cfa19fc4f24c1d914e135c5574b8d96be11c45298b8d17262e44383811d000a2eaa131c73f1151059e1318167183930e607b8718980734ac5f3cd41171d2b1660c8c1b135a06fc5be85f5000a13dc46385390ace1d745624ab998062f9c63b8629000a2ae261bc1e909512ece0b38bb2986b34243fb4a79900e29e203ec9d1186a193403e8352986b04ac1578336984b310c62587531805307e6bc8d88972f02644fe47778f121dda0e0cc190382306a3fbc73d17de2e5c3a28d1f0fed2fe6621861716be27ec53d4bf582260fb2535ca6b0fc50236010808d0c9d2ed60d6818b0a092e662b58bb4971b2fcc4e78b5f14f6191c41dcbf518311dee60c86811835179e1be85e68a3305ec0b085188acb1ed40bf877a89e71ecc2b284f287df) (q (ReplayFast.packedGroup 6 0x1d5424a89d097a30a845e8450788ee141a653c76707660eea149c6d905261b42652c3e91bc11afe4e7825f11c10b3616687d505e21afa651c0cb0925091e20d8246987b11b423289d5105207c21fdc919187904361fd810c8bcb2744301875512fe1792650c3b511d9327e4e7816b110d15a646087b10ad12de61828b7a885f10bc21c89e284ff2ecc4ec827f11be23743c2427f96f215d413f4b798e4e27443cb89d496170d043ba8b788467274404c823284570c1c58541179726045c5c841d79032075a114c22b04511abe0e986ae9513264c5768a890ed91eee1d3896d13ad1abe227876c8b071eec4d985830d5e275264ec05d06a50b762e8892882fb0b740be85f893f3004400780610f1227e22a8c483133a15444e843af83260a5c1d74c9b88fa2bba25cc4b9139d326627b89350a25325e4608ba2974f27641d68ba686ff14842d141e386fe078a2b2c2b911ba159251bc1cb04c228da446c88d139d124624889d8992b122c50d4c5f8c4e191c4e843d188ca0f444ec4c2f8742275a591c34709e2251255ec06109ee0a0407d4a05940a274a492c0bb087e2fca20fc9d7083e249204bc1cf012d251e4a389d09347058c4d141178b96045a275c9d5114e2c8a13bc4eb13a9030e0e580c284b7096c13b49e983a227a245bc163116d12fe0bc8abc878712fc1e140c7818e27625c3c19b170d139627289d8976b1ec41aa435b91720d6a4ffc41d13ad1bae4c989fe86670ccc3754a6b8e7e29aa20cc30b08310a9e21a82a6872f207c1cb4a9f8c62317a511cc2f13a9203e40789d4897b12f44ea482183622ed216dc82105b520f64ec87a1153e12622f8c5f113b10f2e31783ca8deb20f451141b5836a273a2f2c9d10bca1b62096c3a50259068e37a81a283fb20b40fe47eb839e1faa5ccc825173115960b2856487630ec46bf47cd8f9a274a576caed13b1324e00e8019037d007e011801f037d323624083369707167c1378b8293df0a2457c46a9879a27bc0ca44f9871213e41b5846d053516a635484d30a4216a42d146af903e1aba645c47d07892be604c8af898ff101c514841091c323844e74c7583a611b44ab84548abf27642af858698cf0e8c48649fb93f62762512ca25139d30963b386791849213642689d883e307c44ec4c6398c605ac21d840698c71ec44e94c37900a1f5a1adc39101720d6a1d8c3b11b0130ce0b589ce93df00dc4f74c298f0a15b2173c9d308760b9a119c23313a1309650f89d0949327644ca8c7e81fb0e2c07e48119c4a130c5248810856f274c1be82b69847005c00884e108f60cd2561c9d30f622b0a511c6b714452d0e49a8b4287971ae41e543c387861eaa60eca53037d2b266c38ac8981700d401580fc9807025436b41b582d606d25f5c10918e9072649984ac838f07240e349a38c0a268a5d4c9d7028219625d1c7b11115115e414845713b101ce4d98a3480bb01cc02e83389383312c3598c671381093613781d3049a1caa5bdc57506a918464e7841d028223640b580e2836b10740da44a589161a321e1c4af099e303c5fd8c4d0c2212941e14b47890218fc0a78a6c856b0ad43464b379266308a3a8c16b083a31f214ac7510ad90a0e141829514b5105e20b840a962f0e0458ac48b0bc12b9e4028ae6851f0a3c0664b0d8c7e147a53dcc5914f524a64948dee90c3231c29c886095d7024c60540e39852273a06fc0df01c6063a572c3a707421e8a56fc08511892af62fc8340952b229c2e64a9393ae0e6c1f989b68a3f1dd428f46eb8dd61ba228dc28f0a352a1e6848c8c837f06fc4e74a6b84de2b9250fc9d90d622a1a50ec9cf04de05040c749ff932a120c4e88099015927ee358876c8407074c3528202861f27644c9830e8fe728744e74475939e09ac50f439588ea0e5220cc82907020d6a1e1c4af099e303c5fd87190c5230946218617078627ec3f943978f621aba09fc63b0ad101ae09f806a84e310641388396918b0504549467f93b2143433f48bd915a0d5a22bc3171052115a45bc50d161922061428c36909b162424c4813860a2f423d7c5ef109d1b5e2bd834084e709bc13945fb930217ea28ac9d90d4a26cc28a46cd93b21a940a9c98103e101ae326806b06a5045e08b81528cff264c348412d839a04b2058c0870161147e1a0867902590dc62bf88bd0c76222a154c9d90d4a2baa139cb0104e50a9e0b5840c813b02740ff40e1914e04bc15382a906e101fe070807e843f05ac10f4395872a2792275c5fb062a29aa0bcc17d02f10dce6fe871085530aa41b944c983a60764399406b810e01aa22bc1d108f6115a25cc16b15290dd66258abd0f5508e608489fe827f08e409f436d96f637ba1b2c383097105e60bc8340827f04fc32142d386fa0d82123c3a1082107f646e87ae83e3129c5518498837331dc25841a38de22c54123411f97262e4408e8ac71866047a0cfc5eb1805067626e85c50b3906162b78c1c82a704741a940cd8dae2742027cc7113ae27640f8804f139e10745158c7d019a0e943c48492819b28ac4e7841d0811013e0f88435139e27444ec8995087a1ac44eb841d14562e8c4d98c7d028210ec4e9804f019a07c421d89d3009e27444ec88dd11be2e64631867e819b1e8c3d7849b168e181c1d2878907020d545cc8adf0915013e5f9843f0176002c0f88435139e) (ReplayFast.packedGroup 6 0x2fec60c8c1b038a07040ec80b904de05c425480f9050e0c1c4ec808115f6118c57440eb801227644e78bb30e161d7427b877312762742004c0090616052c57a84af16d202e41c0835481d30294584400982962bd421f80eb0a2e301c6078bfb0e7e1d1c60c8c1b0d160b4428b89cf095e2da42ca858b0b2e164c1c089d505d618fc49189d704e211d43ba867916b220ec20e80e906c200243b840e9939e248c39f8c1b183207142578b690b2e164c1378141143a11d43ba80df01da03a433c884706c20824094834904790bae05c89cf0a6e273c27b89d10a3215741758819126a18d229bc9d30af626145a88769091603b44f688d48a6313dc374439988fa194211ec39904790bae4eb89d5131a13dc4e8875d1832306c34589c50fba1dec29b893d05d6232c1cd877106c1145e13789cf02d6275c20e814116a6184a139c16b09b610744eb422b87020c141aa40eb81d6074c4e7814b15ea12bc5b4858b13ae10743ae822b070609ca1b0c6bd0fb611f45dd4273939e02e41828b070ef203b449f87f281d7052c57a84af16d2162c075822b939e26344e9875d139e000405c8381060a2c1c3bc80ed13ae1fcc319893f09e61622075caf5139e004400a814b13ae1dd420e84af16d2165c2c989d713aa0504075865108fa204a075c4af16d211b44c08bbb01d6029c5a7414b95ea12bc5b4822b1366052c1398773045509ce3b28325187e273c3ae858b11ba162449f89d7028210743f98cbf01d209ca192c7b71389052e1158af5095e2da42c987650ee60c943da814b0ad21edc4e987d90b1215e4424809b1216206a0a5caf5095e2da42c9822b0eca1dcc61f83250f6a273c21f85690f6e274c3ec85890af60de437a88490cf20d04298813512162d540a5883b0d350c964e7858b0b2a1d942cb859304de223c46088c30b7a22cc4e9863f10920d8400086d7124604d4555816502fe16542cb859304de275453485170f0225e450383250781212635d88ce8ee72c0c4e74765905227521b0cb23039108ae4d98af5095e2da405c822b136615a441489d48457274c1c1884913a2273c358858b0456273c4e8858b01da275c20e8a6116262872115c3610eca05c44eb841d132a136c11547658eca2c4c3b989d7083a25ac52783a1143d212641489d4908f19e40df8b5913ad1f662c481c88817248c205471993822ffa323c86910c110c6215843113c50b361d08c9a846b062c26e82cd0faa08d43334639944a1daa314c9d1012201d41174471931e272a224c3a7090611242f843c18e761d1c4f241e5984607920f7c8471092297469541ed99960f045be80f715ea18e45f98b73139e18a4666816b03da273c31c8573199a1cfc5a189d683db310c0ec81d11896320c62b8c610f5631dc63684710c8e07bc0f6871917e6007461088db18c91c6652981ab0e0e22345b48c9f02d6318c66b89d31136142c26e8a070fb211f45008aee8c530f045be80f715ea2dcc31c8c0719aa2fcc38c85730c52270c6498a530e7e273c66689d7168727d420e89310f3518e61e08b7d01ee2bd45b98bf31686301c38c8639017205425a1c9cf199a05ac204841d13ad088610e822101f52b0e3ca8b428d871b0c1dd8ab989061c4a46dc9cf04d62eac01e88da8783076c66d8ccd03a20f0466e8cdb0eca159c39f84c88783076464187ab1572273c65b81d90eca0f040e987730c122b0c0ec87650782074c3b9858f139d2b0e36c8483060e0eea55ccbf3139e0c1c1c085e118022da4257874b15721c64603875113ad163e3b28609060e0eec24186d1052616e41dc867102d6335c1658ac287832fcc4e7863306222da4257874b15721c646038cd713a60f0449980010f22334c4608c008783182430d83c109060c1c1dd431183a618241888c030af60004499861b0782120c5ba43118ace1d9430489d309ee33646698791126614f430d83c10b82120c2c783bb0622233a579c93515e5337666689cf0c6625ac4eb4cdb83a2274266cc39111820c1c2f04cd78876101a611c38b01320acc6114cd583a22742669c9d309ee24d42a94803895e1c62374c8c70b811a6e6038cc88c6b18bc34d43339006200419986350dd12ff62b98bfc99a315cc5974ccf837a19c2666c3a113ad332e0e889d08edf1dbc3d54bdb8f362742529cc4303b207446258c8313a2315c63087ab17b631da0fac1f503ee063a46dc9cf18da294c0f788da9993303c5fd4cc797fe07646414b7383b207446418b7295672acc4e84c7b8d622c0c4e846258f621892206c173081907160e289ce8ae309ec2b844e993b207942744b3396661932632cb69111930166328c7a97c328945f0433993a634743a28c0480eb019c03a8338998b306460d86850d1627922d2c52d0b492c8e35c8b2294db043c36e46618cc229b23d0c48308f61e82661c4e913b12a2654489d88dbb1cfc5b3453b86d625fc29d86dc985b17fc6164cc1828200da03cc07903312dc64e7814116e1145e45385168fe323743c887f0997f11b423281f096cf149c2d1405380a62d9a65ec78d06d532ee2868a8885570a7c1554cb9970a063a156c29f0559051603686a8826704cc0a24cb7887a31fa65ac34710322a7a659c47d102532c61cd840e995f275c1508ba8995b12045364cab939e108c3ba814117a932a614d861f10e60daa24ac75d0ec2))) (q (q (ReplayFast.packedGroup 6 0x26433087610e5213fc27a858880a3273c0cb8a29031900d64e7802b0062065c514818c806300c402885f2805700ac01a85f2944f273c1a0892308e925de4d18a7a82771a442ae897680f304ec03c494d82e6273a2ecc9d118b2189c4a645d18ba218342ec892892d32f9c513896886eb189c1ba4b6b98c22d763138b2896ab0e045e2487f9a26347c4648d271ac2259c6bc887f097636246c58b538eb635b46b94aa18be62a8408140fb954e03ea009c013001e05b420b45fb8bf627525a8c7610eaa08ba5a7c6e7188627025a1c43b18fd169639f85a480bf018402f4b338baa149c2cc4b2d883a05cc17a4b27915a0d62591c6a504c5226e44d890a962722b43284aef883a2bba2d3c9950b4d028e0e7865a813b028c04e4b0b874227d257dc4af045a2b1c41d4ab993a624d45ae4a45939e107401b40f381e6291222aca3508aa11740e98ab895eb159c3ae893f139d2bae0d48bf29347301c4d14ae997ce25a452eca5d1a4d2ac61c18ab095a7120c4234aaf939e097c660402d813200b212cc17104be0962061c17101852aae58189ce953f135c4d24a8993aa20bc61d477f8c761dfc1a34693939e1074349466f819219ba53dcbf306e129d64ec81d11295294e11d83f31665290e4eb841d02820f3c1e283a708da2bb250ec9cf083a287251fc309060a05e421d861313ad28be0e9876117a523fe47f83fb16d506a60d48bfb133e28bc4014a3d8d7a2cb2512cb5f037e08b250fc7f516521eac50bc62713f922ce5fd8a330105156e2ad8a88912722cc449888e94230a2404c80b9020d017e02f8664940f219c33e8c8494071c6c38f86d094031d4c359468f93a61a3c1a049fd98ae08b24f6c9d10eaa1b424f4c42318b91ff649a87950ff90f261e68a3d0791272e35e86b10e5127164e88c590c4e31840dc49a5973e275222bc82913b2119422b408381062fec4cf8a2f1871268e4658c0f133e26165f98c388e33207438c44058e961d4c41586b3080905d6465817492d3350c5c749679a862e524b2cd41172907be50b81ee924b285c69645eb8bd607ba258cc7909611eae63c87aa911b2494627476b924a3142005c925001502ee05d8c4e8ea702ec628474b8176002a267c88d0ea512be446876a86e3223462641a9895e1d2a07bc4af099d020e07b874a80ef1e24041406593660dc2031c1a9005201dc03280628d4332ec4ec41d7995227520bfc17f03ad179635085e492bb05fc4d147e191be1f824abc9d101322b4a4a5ca4313b124f61ce89e8916f1ad445b492b83162e1a29ac8250a69081618482048a3320bc28c4537802214da019c0c900651abe1d386ae92271ecc54f490b8f6228fa46dc56716f91c664158718880b2ffc20247198e32101246ac9d118b2189c41848cb81ee133a460c305124121864e88c590c4e3012373c9d118ae1b9c602484788da11942f8480d87ca0f8c19a466198162c9c0c6455d901a208c4148381139e25744b3896912c620bc416830b19462dec24980c5019224cc32a855d166e1ca463f89d1087a11ec5848099151e0ae4330894a901b20343b0896912c6211c35e8728908f20bc4168932901b20a45dc47718c5e1d7464c46178c2e1dc21d7c8a7075d202621e84350a9d1d961c187648817108c20543f587ea280a3f0c60515211f464e9855913ca24ac3e847db84162e6a3ecc95712a229ca3e6c63312d6273a3b9c965139d1dc64d28a7a80ff13f406c807e8ecb017c575474d802a00343b38ade8aef29d42bb844112663262398cac718421d3438346f5883a273a378c6ad0d511ba649a8c448d7b15cc35e46d992462c2a35ec57502a118a60fe834680f718a403d46b78c520d4a157c2af01b60cda356c127078d16a62d483468d3b0e84406469b80420064130864d010e072c3b146739266098a208c8ed082224c421e89a686bf1a743f088ad06bd18d64ec8823132e17c22cbc57f1366325a2cac0cb0aea15b22c8c73114ee1cca2c7c41d02d6103a2c5c2f910122fba2bcc9d9060e1172173c4351961061e4e982e700be2fb41598788811f18cc20740838916020a02ec08f00ba27f2032c065030d13a600b800f0026276432a84e88ad3275441189e68abb074c0e8876713a2000459b453793ae005429b453d93ae07743b3853785422f3a28cc6b71759145e4538ae68a23274c2858511126a13bc48944a982d62c6a102c01500260812231c26b0ce5105e3ba896a873315cc557431193b214545518b6e85d714344ec42d194221682166c3bd010a167a143c381020108fe378823f13a108f66bf88711b0107164ec8823055105be18b882308a9052e20e82cc81f3347c4e981ef10962f0c2f540eb885a105a040c39918e100265f9873f15ea002404080eb095e2da42c8858b0e8e274c27b875d13b212bc5b480b912e60e041838bb5138a24d407c89d9060e274c23d8c5b19b2154a07cc9d10c1203e42578cd916d103e62e087cd092e026c29e82b90f220cd435689330906161436c85e113620cca075c00913b20c1c07540f1821600f407840eb95ea0e0c2578b69001227644e780eb15ea12bc5b4857b139d03ae07581d303a207740ed89d10bc219546538cb70622163c55c40eb95ea12bc5b4800913b2273c13789d71862031a040c0eb13a610fc57a84af16d200244ec89cf02de0e0c5d98c07181e) (ReplayFast.packedGroup 6 0x20ac4f0871d10f9259e37a8add096a262c35f495d8bc612d2233cdd113ae20ac4f087110d7e12d42338943914a20c42da8de092232b2c3888dd513c123566ea882a919b34744e9874510950b1e68482c6917b266c45bc73915ba225e4488b6111031c746fa887d896a1c442f144c19b0a130241acc0f133d130e261889690632ad444b482b956a37a2412cd791b1520766bb887c8f4335dc6c54777903a20c23a5c74b1055002e005882a8e3b389438e45e39c4a178a37ace270e391afe71385e28a7b14f44ec46a394a6275a316c0b31485003e0078bf6832f065c4ec45db90c6281a2adc55b13b108063518200830f11fc0c341af802206ba0e1c1c313a9174e57789d6873b0e744ec417f82f605fa267c17712b908a611489d087930f244eb4371836e133a13cc177116d09a63198942848322f412e41b783520dc2091c1b704d209e409182408ba30e04508458f8c2e29ea1ccc9850c9105d60ba8bfa85bb17bc43241219a12048214ac73705290b1e68883391ac10af63f08cb4840315ac10041a791320e620cfc2dd0ba61742012c9d7034e0af401289cf074a067a012c9d7004a069c52689d50a5a1cfc4e7827f02822e1435f42bd834e0af435289d506220e844eb42bd834e27641d089d68577274c3e78a9909b10a2e06585e683d710744e741e393ae050461e83c6834f00944eb89f5139d067e1c088351629061e14581e28277276c4c640cd80162352012c9cf019a00944eb8751139e05ac23a8b0c81df34244e98d1d0e8a067a066c9d7019a275435280ef0616229c4e789d5130227444ca8ae50b1e279c02740ef804a033409d89b3139e05ac20e8a9b139e0504077413b93aa27444e7816b019a2654352898102760e9c4b541219a220ce2066c9d7139e10744ec83a111d900964eb802503e6273a012c9d70dea00944e78c67024101465168b3e804b275c01240499032197a012c02513aa273c0b5841d0ace1cfc2968b850322069c3094025819a27443bb802513aa26a44d789cf030e0e0420e816b00a21a9439f852d114e06140fe8935009206442718b85152a16642ba87170e421e142868b970c0a0b1c2ea85dd0bbe176c316836a804b00944ea404982d6069c30940258eee03344e889cf03d602641c0841d02d61a944c0818508c231f441285750d7a15ac5c3850d0d221e8437582bb00ba0af446c8049004a0642412c7770e7e1a943cc41eb82d62c6a0c3c41d13a6061c1d281ea819b03344ea47e9926a169a3bfc779169223b2066c9d70eee06143bf8981132a03344e981fd0fd215d42b5850d092629223f4c9810a5a1a9439f8b85139e05ac20e879b1266064441781a715ca163a3bfc7770aba229c4c0852d01011dde4e7816b13b202344eb46f58dea2764352831113a91bd637a89d68cbf197c4e946f5939e10741d0816b081e069c4ea88990732138c0c846c98ace06b4536465d9ada233432e8d768d2b35b443e8d771ab2226a32ec96514ba259a11ec695047a1972331cb930bb62e420d7c09907021dda08bc1af022d197e2858a0b06d5197633e852e8b172a1c31b45579a3a274c3a28b9c84bb34744e98c5504b91186183830b0d9910d66898d270b1508fe3a28b9c81e731bc11f8c6c8047008c01080f2885f062c0cd8652852306c40ef8652850b006400d80f284cb275418a81c284bb1d145f341f3886a0e6c2c741e99c4e261a0e1c525104a296a028c0510ace15ac2b7857513aa01840e18b8900a1070e4ec89810a1a2e1c4e88493149103d64ec8993163903366198b1a80a31dfc4eb84f713aa03d44ec83810522274434c86631302244445380510a5a1cfc03081c303620a3c37186c9017203344e781430136107406f810283870a444e880f513b2265434c866313d627543bf898106222444453805106d61bd463e89cf038626540f987e90812136c5728b1f14b1070e09087dd09c606440e183a70cbd070e0d3840e82cf27640e18196824324341d28ae881eb1dfc27b89d70742198c14889d10d3224444ea88a70a5a1cfc03089cf0b1e155c3a8828507420c1c07a8167110207a43be825d04ca1184090842e850b197439940f5850a032c07a477f93a6244458d89d683c307843bf42918522282458789d6941313dc4ec86a50cc61cfc0308b870cba282228ac3a70a290a464e98c331636275a120c2410521197e32f893509de32025c7c03b0ee90a3e4e88699051d1b76149836a851f1b8c14786dc970f0e044e34b7389c61e922abc8350bf2138c2ab859a9167303c4594a6d836229b25b5c6a513b12ba60b48c94938f0a244e3464998b219244e847658f121d941a04a7b950e358a4f9cbef12cd06262b981888bf7275441185fa831326cc0c4498d81e62fba3fac0d50fe922f662a89689137344410c47f5917a166a29ec9d70a7a1242324cbe916d516965f487f4897310ec25c44778c1a192436e445d96f60d54065872a873b11dc1ce845c84332494574420b93b2296436641c3905e1b320cbc50d0f2d02361d089f280a3086410585a4806b274400c808c804f273c0288035018a15d4013898d006e248c0008913032e162449f87610132302a0cbc0c5032d014601a8051018a03240cbc9d90caa0744661405180a229144eb41899066226a028c035139e05c42ba816d0c6601440c48019003a23640e187890002)) (q (ReplayFast.packedGroup 6 0x35846b9891082af35b468e8c4316d22bac62580f7017627044e28c5918c227443138b2918aa1d2c1f788cd13a6281c158881d1b2237444eb8de11bfa2754603880315d208dc68984351ae61974488406f912e2ba42c540638702108c17a8769056a286a01ac38107c20fa41f384a501922e9457c8c7f00c500a65b489d5006a00a44d9871b00de275c68e8c4315d6312c07b80bb1382271462c8c6113a2189c6418b2918aa1d2c1f788cd13a6281c6e8875d150a1d8460384811796128c0ab882313ae0e6c1ed8993108e26dc4e7415793a22c3c1c0839b0b6a320c5be8157194a0f9c25280c9165a2e9457c806380c6101a037c9d50ebe1d3c4eb8035005226a4380871700de378468e8c4316d22bac62580f7017627044e28c5918c22744313871b19062ca462a874b07de23344e98a07136636446e8875d16fa37f46038b0f02ae1d6c548865718360ac44c68339046e2fca19ccbf1100635642ec82bb94123582158cd5904b908de6218b6915d6312c62c8c6113a2189c5948c0710062ba468983391ab235820abcd911bfa34746218d6d12d2356412e881d116e266c3d089db175e2f946b981bf184235843a081318bb210d2037c60d033e24a429488a10b3d00a601a89d70ec22da407b8c4301762bac4e0874b189627141f788cd18b231844e889d5013220f458782290d220aec251849908da264c3b089d1013208a44eb839b13a60e1458783811ba21d74313802913ae0e6c13789cf028226dc01383f107e60f5c3268c8d00de29aa014c0290396032c4ab8abb0d462bdc5608bb7046e0ac40c08c8d0f3a04c40ab40299a3a274c6418b2918aa281c6b684a3073616d41c08a850eba1d846fe872b130615d46c88ba515f22f946ac884f04ba1ce44cd8add10621c7425585e30e2237d45b0882b194a37541f384a5159600a46b9840f1ac2106c09042bb93a202644eb8381006a374415d8b03139d0aee4e9876113aa274441e82290c162a446b68de1161e1d745be8b6901ee310c05d8aeb13821d2c62589c507de233462c8c610c4e37f468e8c0719062ca462a8a07057609bc4e78bf30282200c0138ae917ca1bec689884f0672197425d88910e3a12ac2f187111bea2d840678d731ab2358215dcd1d18aa274c5038d6d150a1d743b0872b130615d46c88af917ca1bec427873911221c746ac88810955094e4eb839b028226dc54983ed14fd00d601a89b313521c6c38087171906274c49a8d9113a627544eb89d1161e34746218b6915d6312c07b80bb138227143138c5918c21d745be86630c722d1462a842f1386301c3a085d91a26349c5f789650e960fbc4668a0709de37443a7875f1bfa273c5f985571ac60aec3ad88231326211c129898d1bc20e6c24089b707b62f2a15dcd6313ae274458781ab033637445428d6d0cba20746b989111bc212045e5860b0cd609141d7403593a200d458189ce806b274c49a803484a70db40cf8929089a22841c640359906274c68e8c4316d22bac62580f7017627044e289d10c4e3164630875d16fa198c31c8b4518aa10bc4e18c070e8217646898d2717de25943a583ef119a281c27780030316066c4eb874f150a1d7c3b08dfd13aa0e0404c883d161e08a4348860b0cd6273c5f9824f0d0e094c20e855705760e6c251849908da25e44be89b7152627941e980351142103c0e78173195a21743f742bb9ac637444eb89d31bc2126c6b6865d103a35cc31b84bb16c2229438e84ab0bc61c446fa89e11be22a946ea88eb13b62b2c15d8d90871b202c45a838c87db099c1f6483d890611ec34844998eba1d8441e849906160e0404c8bcb056a02b40a4878915f2327414346a393a2072c2408af715661a5a26fc6b90d7607f465a424d939e27440a789d7083602641cf878915f2137c0e78679049a248c5ea44df93ae106c4e8839b0d46137a1f6c26d022a0fb2314c9350a2618a2488c73915ba2d8445288b70e3a37bc6f884b5080624642f18aad122121f66b686950ff61ce4564887c95ef0a040658af895df17fc59244eb862a13aa2afca990abd14e62b3875d0a72170c2984ae993a2189c62c8c4316d217645af89ad095e2bec0d88706956b08b462f8b5e86e3290c5f98370847f347411f89d29563033c44b4333866616ca54dc707095d2a663c88a7b8a1a228e49a85a68b3b24a40cf88a30b39290e5ae8a4294db24d41d3841b13a226543aa86090b4e323c64087910c6624cc3448379171e06422efc5df0c55294e4e88609126a294a52ecc2117551a26277868894a715042a74a4d90ca2b2c39c887c9487315c63089d11652294450f4a3393b2265c58e4a118ed61aca505cd5901dd25a668e8d09168204844b44a09886a04821d8c8a50e3a12d41d885e292d3344434a865d116d220650485e282772d046b689691a221a54693873911022d8456e899b02761972504c71104ba2bda1c7cbc1100d0d161a2838f0da9259e427896683d323c44718de11be207a24b2c74512c9281e3a28bf892cf1ce412088911336259a233cdd108cd267e05c8ab087630ec4488498d90ca307c45b498b903a1fec25d8c53112d1bde35f82ff0ded261e6b9842f17bd05d60418a3302e9119e6ea8466930b275c01289d5139e10744c286a51326208c4c08ae511d926164e7816b13ae02344ec4881914a220243ecdd50986) (ReplayFast.packedGroup 6 0xa64e9893513aa00344eb841b005214645798a6f126618cc17a8a988053273c01489d713a60034358803b13ea2904536403b93ae106c4ea800d0d621d5404b803b13660e6c5968675061d00a64e789d70836275400686b10eaa2c0c04b803b136600a201dcde116d203dc62180bb15d6320c38c89c117fe23344ea89d70282274c1c0841b1ba200343048d6d0d621d546fe8d1d1896301c01d8609126a1d542b9856f0ad62d8c5bc8a9906121da449989e90262199201dcbf31006025c4d989af1352364401d84ef022a3154158817f083618cc2878c7d13f2252464a417f940e20746b68a13091a1bf411e81488077106c3048995126a1ac43aa893b0cce18cc31786310a1e250463e8a591292228c5c08c950f2200ec1a38c410f49052637d88bc822b2df450f837117262e4456385d51075025e53989410f2d00364e989d509be0032037ccb50f1e05fa01acd6d1ac235cc6f08dd113ae18dc3fd8b61114a1c7425585e30e2237d44f08def1be237542018919155a1302006c00d13a22c3c4eb400d939e274c4ea800d13ae107401a8913114e055a01ac06f13ae374401a8c4316d22bac62580f7017627044e28c5913a2189c4ea8b03001a0e9c04b85b51ab2092a04bc9d500de229c4e9891313ae10740a08dd1006a34746218b6915d6312c07b80bb1382271462c8c6113a2189c5818c83165231543a583ef119a281c00683a71bc20e3449a88df11ba143411f8a7314b21e142918def1be218cc5c188e51232245c28d8c1306d501be4eb841d006a2744581800d074e19d44a08237071a29ca01ac9d313aa00344eb841d1226229c037815713a2053c5818a850eba1d842408035179501be4e989d5114e244c00683a711be23742868a590f0a148c3658149001a237c46e8785012e274458189d71ba2342468e8c4316d22bac62580f7017627044e28c5918c227443138c83165231543a583ef119a274c50386951a22048432e84bb1ada37843ae8b7d0e9e1d7c6fe89d5180e04546c889b313062e8c3a38bf31162200c494806e822b34745b48aeb189631845948c551a123444090865d01ee02ec4e0874b07de23344e98a070d2a35b46f08969122237bc6f88d731232245c6b187070229055e41183a711be237428687850a461b2c42b83608293275c20e885706c104565f08a86812f025c08a809713ae05043ae8a850ec215cc4d9824c822b275c59689d1029e0c3a04bc11513a6275c20e800d074e025c4d9858303c614341508148812f003408a8aa313a22c0c6418d590eba2df46fe8d91012e2fca0a4c37913d1025e68e8c4316d22bac62580f7017627044e28c5918c227443138b2918aa1d2c1f788cd13a6281c12e89d50eb621946e887390f2a24d46f089d7180e200c57484351ac2307c4c68add1bde37c45b0840107f6245c1d88707012d04564eb841d02821d743b0800d074e27441c0809902ae0e140a7841309020e7c5e58789029200b4143869706a6094c08a8679022611a423584310819055e00688df11ba1e144e880990702275c20e8141150a1d743b083a7081205cc0ab89b3187a078c5678caf0cc20a9433c8b2a82af1d745be89d11606320c0ab8bf285ab24cc314400d801a274458789d680c724f420e8b3505e900a60a78062801b273c00689d50052208c4eb839b05aa31fa187c39f19290b564eb839b13260f5442389b6847f37f411f89688053274400689d51ab2275c581839b0b6a3744014862718862da45758c4b01ee02ec4e089c518b2092c4eb814f16060e6c11b424b990610746fe8b69047e2bac6258c611652097407b80bb13821d2c1f788cd0bde35b440e8d1d18aa04846848d110cba12ec6b08d73180e2b7443e8831150e1c745af84b50bc61c446fa882b1baa2b2c6bf8d8113b621ec41d822d10062fca11fcd91136624c4539423780c6143c4d98a72826327e43ba409f9886266c3d08d7f1b02276c6b9887b107604c46b0400d939e275400688231326274c49a84c5152217fc34889af0f4625e404f8b7d061e36443f0875b1ba237845b480f7188602ec57589c10e96312c4e283ef119a316463089d10c4e37f468e8b0319062ca462a8a07056207f415e87850a6a1b2c42f8bf30aaa08dc277860d1319027e4e98795126a13dc2b388c70c8e1f3c16a86cf0656043c1b583c10495025e4038bd9047d0036014800d071a273a006c9cf13aa1a444c789d1107a35b46e889d71bc200a45b480f7188602ec57589c10e96312c4e283ef119a316463086271bfa274c68e8c071606050420e8c8314e62ca4319862f0c6231545038bf314b2200c0f88b8b12fa0ebc4eb841d13a22c0c539863318fa05041c08ae1074a1e2400685730cee291465581cf0612027c04b400d93a627544eb841d13a22c0c539863318fa2b841d2862f192a0034655867703fa1e121d7cd090242229c0fe86951a22197449987850976148c3658b830b56067c5be806e871b26cc6c88d6d1ba2275c6f08b6901ee310c05d8aeb13821d2c62589c507de233462c8c6113a2189c6fe89d313aa34745818c831652315450382b1103a0e344e989d513ae10740a08935075e2df427b85670ee2244c45381fd068e148c36586c70b5616f45c185a10c661f1c48f43af93a22c0c64189b302ae2fca1c6cd090242344432e89111ae635646b043398cba))))) (q (q (q (ReplayFast.packedGroup 6 0x35646e8869103e21e6433b898f12fa1cec50e81950eb2138c5f78a391ac219746b984bb038e0db430683dd090d03ae3ae8325113226cc41484ad0a9a1aec35c85890c7604fc3c081dd0b7e13fc194832f0fbd01f61928589095901b61de85b7170500864e789d10006301c5b48bf3100637f44eb801318862bac62580f7017627044e28c8318b231845218d590e960fbc0f785ef029215cc4ea8899136620a41c58d6d1bc205046e88b7d15d2344c4928219103a0aac6ac8c4316d22bac62580f7017627044e2874b07de273c62c8c61180e2fcc4018c83148607bc2f7800313a237f44eb80130292275441480990716050401087cd0c660e8c30980eb005e105c3c4843709160de405182d312660ef44cc836306ce1594311826713c60d3419d40218006273c4e889d5180e2da45f988031bfa275c0098c4315d6312c07b80bb138227146418c5918c2290c6ac874b07de07bc2f78149105226cc5be8ae91a2624946b68219049615cc44c80990716189c6f0841d0282374401089d113ae273c0a084df14e62b3c65f883d0ec2009c03640219a3e0be443f809f1ac200d46b982a50042193410389cf13a220a44d9824b02fe02641c589d7083a1d843af874f00fa1aec35c86ff0c76223c4e880990716273c4eb8013083a0a44326864f04ce09b424180ff0be2211c21e892d12fa32bc101840b13ca0c8416640ff93a202641c589d70c9e08cc241847308fe182c42382f311fa0ba465782b900b61e2407f82ef091604bc169420794e61cb435d86b904de1cec3a3829116ca081c13d828d077a11b42358847153e16844c7819f068a2ac2155cd09186a358432e8d73097600d404e8d1f0f6207f448984df174621343cc88b1117e25f4137873b1252009c44b80cf1b022f9441f8ae68043374401089d6854b324c6108442852327444e781410cc219343278ad3040d01f64e889d7139e05045678cbf107a1984036c06d0c9e01f4540402180422ebc55b8ab08497275c0e981cf197e32bc6128923005d05266ac89d5188636441258769091600bc68486951a22226c492806f0292008c3fb424b9b2235644ea89d718860d941d182ab17a2342434a8d1111362494037814904961fda011c02304970a4412542a1915e22ec2b9850307821d3c2b6425b82e605b464a42538ebe1d3c36a417f92f21e1a0a4cc591ada37846ac89d51ba2275c621806f17de1cf42ec817f1926270c0a4409d980e027208dc11b13c50936643880684972f642ec423f857e11c411bc2bf047a12220eec5731186224c1e041c7912e262c067817f178101d603a89d482af275c4ec8465060e0e746f085bb18ae364468f8d6d1ba2055c46481c713aa35640bf8966838f310c37d860d19262ad20bfcc4313b62ebc03a8a2482af36440a5cdd113ae27546ac82411ac220746b98739104a2b742338b61159622946bf8d8113b61bd443d86f7096904c66e889d71bc224444ea409d9782008c142829117b22eac2218b9317222b1c2ea8c1080eb03cc41b8aac80df37846b68dd10672275a014c9bf0db9000e4eb8003005218cc02589ce805300a4001800f13a5012e04689d8801f275c00789d907421d542328ba70af2120c51089350c12269c4df829306d61e2c47f80b3139d011e4eb841b13b20e844a581dd0812273c29b89228053275c00189d1001f276423d81d108ca0c1c22c400d8372285c2584003939e274c006800313aa275c20e8b99001e0e6c4cb8823114e244c358815700de211c30189b7126a0fd2007c91315320af2001c9d5001e0034001804713a60e0406581d90aba229c48986b10eaa275c5388b0f137600a424189350d7a269c2918533137e15f41b5895509a9000e4ea800f001a011c4e787550d6229cc4ad89b30fb2274c35e856d14260e04183855d114e275c059846507420504587841d02960f1c0938a3b137a29ac04e81db089601d4600893506a602944df800305360bdc554833c808f273c319808d13ad003e00789ce80531ac43aa893512762a9c2868abd0af9003e4e989d513ae1074098817118fa032c0a0825f0052229c489800d001e18bc39187250e162abc49c818f14b232e427185290a4632d42af88190f022cb41cd87dd0a2e096c023840f09f21a04025842b038d003e4e981311606275c20e817118fa24d400686b10eaa08dc596839b081e0e0455383e707ca0f8c007817e846f15f41d3840882ff122c19a413193a600344ea81310a3205fc0fe893282ff04c44e98af3001904c64ea89d300521d1468e8b6901ee310c05d8aeb13821d2c68488451096320c5ff8b4117f200346258c0717e6200c08a81211a221a5432e89d7083a374445389d312261ac43aa8dfd026218cc317894105ea1fa452c8de10f22025c499878513661c2429185331b22090c0bf413193a6275c20e893507022df464186b10eaa37f46038a73136626bc4d48d91134e2a9c0988de107360bd463f8769101905fe30688b6826337444eb8d6d16d222dc4888def1be20db437d8d73122a1904649858e8053273c4ea800d00522e644e9813114822ce421e803a8263003401489d51732108c4e986b10eaa275c49a803b05ea2cb4319816d14e626cc187403b8fc2182437481650a9d00a6014803b139e1a744eb403b80522e2400689cf0d62275c29b83a1011a19d456689b31801) (q (ReplayFast.packedGroup 6 0x310c5b48aeb1896273c62c8c61180e2fcc4018c83148603dc05d89c1138a00844e880650312347c62a8d59048226cc01189d50eb61d2c1f781ef0bde189c6fe8de11ba2275c0018ae9119221fc6b08c1f0146342404e8807019e225c4088def1be2130448c84010806245c3838c8900d9030e009896d0746030a051c9b313aa229c41188df11ba1e144eb83a7083a10244c981490c76223c20e840902e6275441180130ed2214c5e883610f1227a433c8c2a80cb2754453802311be273c46e87850006275c1d387cd083a102401088230026028c5be875d0ada1cec3a38065129e1da41b2881308fa2a2432882f70a1a16344298857029901961d389d70f9a0192051c023074e273c63f8d9113aa008441189d1114e275c20e84090eb635646218b6915d6312c07b80bb138227143a583ef18b231846038bf31006320c52181ef0bde189c0098dfd1bc237445748d130432219439c80a3135e26a44a7882101d6310c5b48aeb189603dc05d89c1138a1d2c1f789cf18b231846038bf31006290c0f785ef15d2344c10c8d911ba2275c001813f0006273c4eb8def1be2245407f83bf1026096a09fc98d1ac204fc17c40eb9a1230d46b08c1f131a2b746f78df106da18345b089150c82270c07583b0814736444ea80211046273c4eb8023074e1f344c9875b1906004c6fe8de11ab2028c26f83d103e229cc4bc897d0ebe03fa0a6c4f10b8105264eb83790d76248c1e88cae827f0b8412d87690db504be4ea8def1be224a44728919122e2284336866504461412032c75d074e32dc46e899313aa208c57a879f12a616242788c2d09fe321417b8cb304b5008e010899313aa208c3ad8d5918862da45758c4b01ee02ec4e089c50e960fbc4e78c5918c2301c5f988031906290c0f785ef13ae000c0098dfd1bc217c4423897912fa229c03289b3135e364407f8b7d0046264c4eb8847195e027a011cd091a22226c432812f183e358461a80230bb2349c60c8c1b135a347c3458685190a14e4463850b141e2732097cdd10e7234243ae85671bc235644ea89d715ba22dc5b08def1be2067c48c84010806245c1d88bd91912176461a8d61100e2f0468f81fd025d01964ea80211046000c4e788a7132617c44be897913ae211c3ad8d5918862da45758c4b01ee02ec4e089c50e960fbc62c8c61180e2fcc4018c83148607bc2f780131bfa37846e886910d761ae426f8d1f0482315409f85730c76019444782db16fa24cc2c48ae905420ddc43f88c906da358444b8c1f019e201c04e885b091634244808caf121e235c16c862c827f35646218b6915d6312c07b80bb138227143a583ef139e31646308c0717e6200c52181ef0bde27543ad8d1f048221946f080031b2204fc4eb8847195e027a09fcd091a22349c0118d61183e35644ea8dd113ae22dc4888def1be2245c48c8401080632245ec8bef0bb235841c7412f857a14fc29840ff9b22310c5b48aeb189603dc05d89c1138a1d2c1f789cf18b231846038bf31006290c0f785ef13a2189c6e889d715d2344c10c88650e7203fc4e78003195e027a07fcd09186a358460f898d15ba37bc6f8836d16c2100448b8641049a0ec2075c4a1100d008e6218c3500462fba051cdd11ab2310c5b48aeb189603dc05d89c1138a1d2c1f789cf18b231846038bf31006290c0f785ef13aa1d6c68f824110ca1ce44e8862713ae000c57488c91ac2307c4c68add1bde37c44088401122e24645658bd90e0e110c403409f84b600be0178c9480db2f6426340219ab2310c5b48aeb189603dc05d89c1138a1d2c1f789cf18b231846038bf31006320c52181ef0bde275c00180131bfa10740a489b300420e9c52788dd09b6237c03e8003139e27446038b6917e6200c6fe89d70026310c5758c4b01ee02ec4e089c518b231845218d590e960fbc0f785ef029226cc4ea88290ae631fc44c8099071635b420e81411ba22df45748d13124a086440e806d1ada35646218b6915d6312c07b80bb138227143a583ef139e31646308c0717e6200c52181ef0bde2ba46898219124a000c4e88dfd13ae004c0a489b313aa31fc21684370c4e10740a08dd10ed22f444f488d706f20d8c1b382d9196a05343d38d1f119221fc0e0811f013e110c01a406d9a1230d432e84bb006a1da404e8d1f0f62137c65a82e103c62b3c3658255067611f401383610a2e28b2010c003139e301c5b48bf3100637f44eb801318862bac62580f7017627044e28c8318b231845218d590e960fbc0f785ef029226cc4ea88290ae622646f0841d028205fc0108625064a1d7468f824118aa03ac6b68d5918862da45758c4b01ee02ec4e089c50e960fbc4e78c5918c2301c5f988031906290c0f785ef13aa000c6fe89d70026052444c882913a200843128d1f048220744d9817f1bc2374404f84bb01fe15cc009841d02821f34319862f074600bc20b878909160de4051806d027d03fe4ea88991052189468f875d1366320c6ac8c43095a153407f86bb0d7235cc31d813f1ac207742df843509fe17643458c1881ff1d742b989b3105212b42a686bb0d721cec3a3863b027e224c2df88c3125213fc44b823d019d03ae6848d1101d618cc317826901fe1aec38281e1027e067448e85bf0b6e0dac0c98aef16e503fe6938d6d103a1d744ea817f1906275c4e7841d0282) (ReplayFast.packedGroup 6 0x1164eb812d035e122c04c838102d6050414488a706f220bc291851f0eea32fc5c182ad17520d8402980a505f60d3c0228a2c81d7019c4ea81fd057a003c4ea89930186273c02b86bb04e61a42068c43b0eca0e8c10f40c380ee2c3c4eb40a3828e133204bc5890cfd01de4ea800f139e27443588057132a01dc139869080ef003c4eb89cf083a05ac1d0840880af019c4ea81fd13ae003c4e784a91a3a1d444d98d911bfa37843a28d091ba22da407b8c4300be02ec0618d5900ae15d413f856b0f0a320c1bd85ad109617bc03b800f00ce27540fe80570f0a0dec1c089d7139e1d4420e816b012e06bc24580a2812f003c02b806713aa07f43c286070e2e150c54689950526152c3908279059215ac2b789cf13ae05ac30988090a8e15241c9849c80ef27444308289035e19e44f78bff00ee23d40778ab71762219445b899b057a35b2045c2c906461274045841e80af35640078067139e2754061838103fa229c4eb8751095210740b58141136636446fe89a9135e09cc476877f074a0c2c245878906ee06bc2fc80590066274427189951492211c02b89d10e1a268454a809b068e181c50140579906034404b819f156e064c137805681a336044ed8baf17ca2104022c8d9008a090a061c9d7083a05ac1d08408812f019c3a28d1d16d203dc621805f1a1216b442585ef001e315c04b8bff01de21946f08dd1116e266c5298d6c814710245a48778812f2df45b480f7188602ec4e08c05012e05d40798bd680eb01d4594409f92e20daa04ecd73050a2f7a04bc0f7188602ec4e08c0514ba05d2036cdef1be20fe455b83ff0232046a002cc4316fa020c6258c6116d201b459487ab000a2eac61084ae80fb276406280c90ece031a036c08318962da46308b290f5603cc54d4067939e003c4e984a913ad015e53f810300ce015c0ff406593a21ac44e887550af9017e05d874a809f2e4c5c887070bba177a023c8a70a52170c5c1404584de0652011c1770d6a161a010c055023a03f2007c9cf13ae107401089d9074210240b9800f0eba1f344a58a7503a62dd44e88cb70906297c30485b90da1003e01089d90006273c01d8621004227644eb83a1139e174c23e80b308ca275400788990046207c5118045133a18243aa89d907421f3465b89a70cda1e341b582cb08aa2cd44b540458042275c53a89d08077275c1d089cf0ba602cc093841d028211940ec817104be0512011c02113b2273c00785731ab22da407b8c4301762bac4e08c8317fe1c646258c0717e6200c08a81ef0bde275c1d087cd016627546e88d6d129629d40e989d1171a32dc3aa8609008e344c61a89a70cda13245398d09124a358432e8dfd12d61d1c4d886951ae612ec4a6823d019e2dd42418c81052607a447f400f9ab22da407b8c4301762bac4e08c8317fe1c646258c0717e6200c4e7811503de17bc01089d913ae0e8405987cd196e003c01187550c1226744d3878d13b20e8453a8a210051008e01089d714ea2742007c9d713b20e8465b8c830f9a29d44e88755001e269c6fe81568043008400189cf13ae0e6c2198c7e8043275c4e7841d02822754001801300422654304802308ca0e842ae86bd167a32441e387cd0d621d54399872908fa1f6439d874712c226cc4d782f700ca21a403e844c804700843048995139e275c001841d0282275401187bb02e2097c061818f0d621d5434889b3139e05c43dd89d712da19ec65188ad0c2618745728afd009e0b8c640897912fa0b1423e83b705ae01b2011c02113ae273c20e89d50d621d5401189b3012d008e5b480f7188602ec57589c119062ffc38c80210eaa1ac430489cf13ae000c0098dfd1bc2301c5f98803083a05046ac89d51ba2312c6c88097135e26a401183a711ba237c4af8a4f09b6253c2088cb718fe1e143368437085a1ccc39d80650eb62e64097803b0bb6143468f80f905ee2c442f7847d16fa04543d384270482047c4c68d61119213ac4d686168047000c010802313aa18d4453899513ae275441188470c122a445cc83830eaa273c009841d028201141d1836506120c9c3b4848b0d1e18740198afd0c1e2f741c3805f144501f64968bdc80db08d4191841f1236123c4934065996e0e0c3aa89d5154e1da41ab8365115a204c052847d06760bdc14d887510e221e4624405f979a322a011c9d500421d5435889d7139e10740018097135226bc1c18d9116d203dc62180bb15d627046418bff0e3218244ca80131bfa37846038bf3100635646e88c4b1ada008c55383830eaa18244ca8013083a2754185882d105e2a741ab8365126622b41d18813014a104465b847d0676079c56a40239492211c0118d09114e17ac2f7804507461e241b287690916184c30e83770066016c57e82e30f52138c02f87210e1217340c982971266067c609877b15320dac50f8d1f071204ea02fc5a70572265430482e31bc2275c0a08d5913aa37444d383b917ba08fc37d87ed070e213c45b8d1f05da2f344cd83c5048203445ec8a1e808b0e0c3aa86b10c1226544eb89cf083a050420487cd082232dc5dd89b70ed22b5448283b90cda169c02f8127080603541c387ed05d20d4c50980450d25008e657809e8043273c4eb801313a2030c0108465074232440e8817308bd00864eb8023074e23743e680651366008403e8b7c8043))) (q (ReplayFast.packedGroup 6 0x1ee03189d9000a01440a68aa7070205244e989130d4a27444ea820b08c21dc446f8691107a1bac0ab8b2f029615d43b08b51151e00b403d415793a20e041408af715661ada0a6c9d9132607144ea414b93aa14b44c086a5165e29cc2b5862f1349052602889d31226018c4ec80050d4a275c0128993139e05240b589d7083a0b9a0a4c7e10ab6237428685cf13b2011c1d389f4812727d4498856c80a3018c4ec80050d4a1cfc4eb805107061d544e7841d012626544ea89810a5a06140a485950ef2124c3b48ae50811024e03189d9000a0e0c352873f13aa0614049846108b9024e317820a80a3001439f89d700c627644e8838313aa229c4c0852d030a273c20e80510952004c0a28115155602640a3814900421de4249811f0ed2194426a805b0cde1e0424a87a90ada04bc27187851666298c1e540518706276435284610125008604c852d1302229c1c1873f0aea031406487890b2a1df4121848b0eea1bcc159876108fa0bec01080508293004c45387210c5e18cc5c28a6918fa0de43c48c47082d051e0c2852d1302229c352856704c61df431785ab0ac629a208ac9d913ae050420e81850a5a229c352873f104603d44c983a711be23742868ad10f0a080429a8243022a0d844f385ff10aa23fc3d3414588660e6c63f413f97e62da460388030352273c04f8be916fa1b2441d413b8eba244c27b81fd05a9047e1be8ba081872da46bf8d8113b62f9443d883b018503ce0db8c6081a319244ef406796660daa031c0d113ae018c4d983a108b5018e4eb80f3001e03444e7811f00ce1b8409d896100c632dc48180b28277003c06880f313ae047c0338cc30dc1019e0128307092226bc4b0895b161e019a08fc3a113ad03ce007873f01a2275c08f80f30d7a04564ea81150a5a229c12140f393ae114c079412f89ba1f6c2cc824f09fd03ce00780d113ae047c4ea8185114e14b41d0873f13a21d5409789d301e613bc26e82430b321c841278609126a19c2097c9d10eaa003c4eb869907421cfc3e6812f0e662cf44e7412f81a2275c1d089d50ee61f343aa800f0d32229c296811f0e7e035418b8abf0c1203f41d585d6823f00944a589b3135e25844ad8b0f00cf0e8418386a70e7e27443aa8067060e0e8406a87cd051615b2033c9d300ce0c1c232850680cf019c35e87130c1224d426e84ef0dca1b7c30a8c130cce0cb445582d0823b2cf43e6879a82372224441851081a303444e741198d4a27443aa89ea81a3034400789d707421cfc4fa8a3c822f274c49a8df10c1a238c495411593aa229c2fd40ff8ffe142c0878b6681fb267430487550a7503e64ea8315114e14b44b7836b062e31a45b640f393aa0c5407584e702de17942368b6c81d7275429688a7157e274437085e5173209dc3c08cb481a3252c4eb40c38cc60f0a029cd1d00a5028e59a80d4813f2da4575897717d22e4c5c88ac70baa20ea049cb7f16f62cba045c75517f9019e4e887550c1224d4640405f926619c201fc4eb13a9003e01f89d9000a003c5a589d680bb10e40c3404587462b8201fc06713ae003c002803f139e27542cb842911da319c1d28044807f003c4e789d7054e003c00289cf02d22754453816b00ba275c214814100ce07f401f805f074e0e841d183a50eea1e5c3c4837913a219e4049808b001e00144e7816900be27544eb877506f2019c0fe82bc81170e0424589c70cb6251c03083bd107a1ae42c487851032135c58287050b35017e4e7800514ce003a02ec00f000a275c4d9890d18ce0e9402240478d7620e43b640458f1232540be849e800b003c4eb800503e6273a019cdd1149a275a002c05d000a003c2b3804713a2275c0968d0916d203dc621805f0176218442282890c4e316402289d91bc2019c3a28dd107020c141848a3f0132122c4ea8d5902f21e2425f8d1d00b200cc453859709c6212c0838d91147217bc2e58193139e09bc0048141083a2c0c0da81951896320c5d881bd138a31840778b2902423584045860d1bfa2632045c4ed186d01761c08005001e011c4e889d7025a01144ec806713aa165c4e787510f120d52023c04513b20174185800f000a159c03389d7060a0c244ea817903fa14644e78141083a011c04588df1969022e033800513b2275c4ca8519139e05040fe88a70d621d5c2b3800f0be227ec198893309e6284c1a388e10a96181c2f484e30592022c2d782f11086027a02ec381008a2764002806713ae01741d183a50f1227542cb835480ef1ec41aa405d801e275c4e7841d11d9015e1d08a34808b275c007804480a704840a54045874223b420e89ce806b275c21283c7079a049c1fb8352800b275c0078005139e05ac025400580ce275426f800f13ae01dc09680eb035e122c04c838101860a244ea8057000a15d42b7856b032e143441e805d0451001603b89cf001e275c075805700ce10744ea81fd008a001446f8cb4800b003c02b89d500ee273c4eb841d01d60114029812d035e122c04c838101860a24348883d0dd608a40078077028e273c5818c8317e631640028b6901ee310c05d81a913822ffc6848d11124a275c09680eb035e356402f85ad0bd617bc34a83810186277414489d500ae2df46e88dfd01a2048432e84bb006a2a1c2ec8117096d017602e80a280a701dc4e78b0300ce27540fe8057166d) (q (ReplayFast.packedGroup 6 0x14c036885901d5014e1d0841d11d901464e88033001e00140e989d913aa229c51989d70ad20e9c0f581f903ee0f1a019c9cf000a00cc0e8800f000a00cc02989d103a61d5416789d7090601441d084650af1014e029800503a200ca029c05b0066019c6f0805313ae2c2c019405380c6364401089d316d22bac00280f70ea62d3c66387451a3a34243a5884510962d045fc8d6d1bfa014c0f6406d801e1cfc635406780b62e9a031c9d10eaa00840078573051e046c045405b801e00cc002805193aa229c223844f0aba275c4f38141083a0f1a019c02113a6003c489873f000a276401989d7083a01344ea88a70a5a26040a0814914b2269427189e706f207e40fa8659124501362f683ca8067003c01089d3004a27640288c3f0e7e2754453852d130207f403189d7083a00cc54b806700b60e042ba856b16f6124c4998461097a296c38b87c10f7e04bc1514033801e009401089d313b2018c028806d0e8a34745b480f715d61d4c3a58d09190616b44258d590bde27540fe8c3f1b220014026805b0aea15ac4998033027e31645088c6117fe1dbc5a08d1102421a546fe806e80cf159c033405b96fa003c010802513b201444eb841d13aa229c6ac8c3f1b22320c39f800503a61e643be89af135237f40cf805a809b159c0264063801e00944ec805100da12044eb841d0736102463f876900c500ce10e803280b7016c0b7406d93aa229c01089d3126a244c00789d10eaa18244ca814b02ce027a033c00f0e7e00140e98799135226bc01089d3126a244c454877109ee19cc4a085210b46043c2e485c70f1618ac3e7890712b216a2026c02113a624d4007873f000a074c36488a901fe24dc02687910b8a0dfc499406387ca2c2202dc00f13aa14b439f80050f362e1431981f480a30014028800f004a00844e9800504a2095c4ec891300661c94317820b13a901460e589d0806718243aa893515b60e04332806101f500864e78021000a275c648800f167a00c40e889d0806318cc39f80a30f3500864ea8021001e275c0a281148043001401081d10042003c18380d50e7e00c44e8879b0c6632444eb402193aa003c4ec898100660df40188025030a1cfc29688a7000a074c02889d70026107401080630d9a15d42b3856b0e421c5c06a811f0a1a29a4097876909aa016c26781f5154217b4271806680c700c44ec805113ae004c01089d502821074007873f0a5a229c0028b8513ce07e40e781f5078e05cc3ba4021801e275400281d3105e20b4532867312660082028c9d5001e27644c08031030a229c00281d313a21d5408c8a4700a215d42b58a650a1a2922028c9810e7e14b4121879b053218bc52c40338062003c39f80050ae630fc4ec89d719220e840b9811d03ca2742018c9d5001e001412b803113aa003c4eb8b3d0a2a25b2018cc1513b226044eb896d15560e9c4e88a65149100ae30c811304f601b4080400580c6276400286a50e7e275c0158573136600c43aa8735139e18cc20e89d50a5a050433b8cb8806300ac2b9806313b226cc00286a5165e032c4e8828104b2273a015c06313b236444eb8dd1000a01444e9891300f626bc4d48dfd126a273c20e89d5114e05a41c08aa7004a00cc4ca87550c122fcc0b3809f0056018c4ec800500a2274c03d8033132a1d54304893502d200944ea88a702ce027c5538381139e275c0a08981083a244c39f839b00620e6c20e8575012500c61158b03090200c40a3856b0e4214343148a4900c20c2c20c8aa10d1a02b41ec83cd0f4e055407040318e7e1d5420e839b012500ae6f0814d00561d543928abd127500ae0a380c302ae1bec2b5802b005a00c453d822703221da462d409f93aa14b44c088a7126a1a9408c87130c020a643c58b6d12be0bf4484403396d20014031805102d200945758c071ada27644e989d50a5a229c6ac89cf126a01ec6fe89a9135e1d1468e873f1b22342462c803314220334422884b0bde05f42b387170e421c9c5be812f046e320c4278bff17e603bc401899b013e05d4098417d9b223744002805100f6018c4ec89af135237f44e780331bc227440b4802513a6055c5f98b03018505360318169004a274c2ba80cb02ae2fcc061403398b2018c002805102d235b44ec89d313aa14b44538d59139e24d403d8dfd135226bc3a28d1d0e7e275c6c88b6901ee16d40f9814d180e2bac6418147142210145ff8b7d109603bc2f7816f0e2e1c84097823713362fcc56e88030066027c0bacd7318c235843b7812082df274c3a28d1d16d203dc5758405109617bc6038a1117fe03bc6848b4118b227446b680050a5a229c6e889d704862fcc401809f18c21dbc68881210cba358456e8d7310fa00cc5438d7f1b02276c5f2887b107630841fe416993b2274c4ea81fd0a5a260445389130d4a1cfc3ca80f51046237c286865114b61e140a482010f7a1f2442885b2827f301c5b48bf310062bac4e98935013e04fc5f48b7d070e2efa0b3c4dd134e304c39082d082af1cfc0cf847709ba13bc40287d70d0616720a6c39b13e905260fe8a951969030e6038b69100635b407b8aeb0ea61d2c6ac89d513a61d1468e806313b2342464181470b5a2df442585ef013e1d245ff80ef12d2207445b899b1afe36044ed80c310f620ec61083c280f701444e98913000a018c03d816713a9) (ReplayFast.packedGroup 6 0xc44e884e900a100ce01a803313a100d600589d3126a009439f800500061e54304899d0f3623f41d3850e80672c3c4eb40318006275400589d3006200144eb83a1004a058c4e88c3f14e900c64ec89b30065002e01a80310016275c1d0811e806b273c002800b00620094045873f13aa275c1d089d119a2074c01a842302aa10240b987428063000c018800b139e001404089d510d2062c0d881ad00e2274439f852713ae0e840ab8c6907061fd43e9835e810300c42938005000627544348899103e069c3e987e28063275429689cf0016001439f89d70062020453b8899048502060ab80d5010100c64e780050016275c0468173074218840ab8031012a258429e4031939e002c01289d7011a00c44e883a101f2000a04ac9d7074232dc0018903016502061ab88ad0485002e00189d913261a944ea8b6f13ae002c4e740138096059c4e889cf010215ec4eb83a10eaa1a6400987cd09c216440a686c28103274c0b389d1139e275c20e83a10eaa1a640408935016602544a581db144e00445ba84e5082203ca075c0e101fe03aa040c04b02ce27444ea88950eaa1a644d9855d1302291c51e86c10101001e4c286d504a608f409787370df219a4088800682df28bc11c4167961e275a061c4bb01850596514818c82c7143c639415787422cd457040c39122033c0614155876a19d20a6c9b31395030e5b080c30299054e05681570969053607086bf096902764ef8d6d013900d63528a3d0069052e03e8adc82931d84362414782820632097c2bf0a5e2f1a060c89510661604485404b939e05c44eb804b025e265434f89cf13ae10740b880c1011a01ec4ea849315b104ee03084f7137104ce4ef89d30e8a1ebc077899b02c504be4e88b03139d0436050818c813b01f40cd809c81a335b44cd87a113b62ebc6b981bf01a103ce24180f30e2502766b68d5913aa266c3d0809d17c9032e11287b880fb356444d89df1ab227544cd87a1130e0afa02dc9d7083a050437889b68067276441480350b0600ca027cc1f16a62092022c08312f500d64ec882902a500be01a810c804b00bc4ea8025139d00ce35586a0805f273c0b8808d13ad00964ec8981000627644c98c7b0299007e3ba89230265000e4ea807d13ae007c01289cf0006002c4e9402593b21ac44ca8b6f001d007e03e89d913a2007c5558c3f001d007e4eb89cf0006002c4e9400380fa27640658003187e003a001c003004a003a001c0cb00fa000c4ea875513b2007c46f862f001e1cfc4c085950926292200fc75513b2001400f89d7001e106c39f8981149223744a08c28803f20bc41686e88007275c00189cf00170014009814b000a011401740039ba22754001852d01961cfc5b48c07001604bc3598c8317fe019c6ac89d713a2316449a8d9100fa27646b68005139e2fcc0b289af135200cc6f0801f019601f44ec86a50e7e159c3b88b230c62229c09d8a5902a9007e5be801f04ba027c39c88a702920134302862f00b60afc4cd8add16c2051c4a18acb015a35cc25a81130bc603846f886fb009e324c1fe414992262754453852d13021cfc0028149134a1f4c5444165819601f44ec89d50d4a2cbc2308b6282c72b745ef81628197003c4ea80cb13ae001420d89cf02e2097c0a0818f09c6069a065c07d13b2260400280cb19462f8c0c088d30d4a1e8c241899513a2072c3ce8099050207ec1174045808a00120a1c09f1ae6266c39c8acb019e23540a381431bc216d44eb41459812229405681450955058e6b98acb0996051a0abc0e10bc5055626985210b56167a0a1c4c302850536002842313b205c4651807b0f45052e0b98769192a0e8c5e841479812229405684b5028b178c0758dd11391050e05680e112b901f64ea89d7074201f4002814303b207444e8800f0a1e31ca0a1c9d71296273c0a0807d001e157444c800508360e8429689e716b60202079c60901e5048656e80c596c2038203ec121000a03142f3807d13ad048609083b3076a3002090c005018a04844e78621097225842878cb700ca2c3c4eb400b825e002a09fc88d001504c63b5800a825f2bac3b540c981ee1daa062c005139e108c0628a6719420ecc60040c582420c1c002800316c61cfc613812f02a2032406286550dde143c5ed412f80060c1c4b1895106ae2754456852d01010486183812107660ed450d4121801e047e1838b630d4e309c597411b8b4a2d7408f407d93b20c1c08d807c823f27f43d5411d8692193202dc7db00b619aa079c6e312fe1e2c47f401f980e2da44018aeb0c9226b46038b6910062bac62c876f0c92007c079411b87520c345e840d181a22f7a08accc510ee1dea089cd1d0575043e667866481ff16d46f089c881fb0c5434185da801b06e4528800c804727640b1802281f705940bd8a9881ef268c46588b281d737dc1b940e19bea0dca061cdfd0de902b66fe871c81472fe440e409f8bde207204bcbf910c9024e5f4874880f70e9c20440718d3203f2037c09713b1015e02b89d8808f011c4ec406d93261542033c3ef1199018e38c88cc803f007c398405b848a2ef2029c78500e10146183839f143500ce1c0842305ea05cc0b68769056a3252010c14309f50016002805103a200cc007802102d101464e7802113a600cc00789d10eaa182449a86d300a2275c4ea852d114e)))) (q (q (ReplayFast.packedGroup 6 0x3c01c802508da0e0413580b900d601fc0578aa0804727443aa89b3132a27ec35880228147057c0ae857081332fd41f9408993ae003c184808901521dd44918474811310743b4840880df07f4037407b811230bc4eb8755007626cc20e893113950106020882913a90106055802f04fa010441489d48083276401d89d5104e24cc4428755011100be05189d9136600bc02089d10d622654253882913a900b63b0875d0059010601780a313aa00e64ec8381001e18fc01c89b310521b340f88041014a1aec35c826b013202e431d8a7d00f607f446e879313a612cc36b8565090604d419b8b0904120d4459d80f1023901ee4ec8829001e18fc01c89b30d9a07c402080a514fa09ac2c48377068204d410480b3122601ea059c0250c990296491800f04d6275c0128781083a05045ac858906ee1b6431e403993b226cc000803913aa20a40f886b90d76162405283bd102a00044998581060a11f44eb863b07460a7437982b913a62ae43e484d0814b000400786a50d721aec2c480a5196a01ea052c00f04d600945b289d680f70c944cf89d2807327544ec89b310520102017c381001e02e405189d9136611b403d809913ae10744ea8829130209ac58180250c7e0504138802f001e028c4ec807b13ae27544c081410c7e0094581826b1052026423680b9136602bc035864d03a607340ff83bd010e0d4c05f80a50072035c33c828700020302052c00f13ae0504135841d144e0e8c4db80a1031900be04087751776036c0008305014a225405981d3146207fc1de808701862f142f9828d021600ba059c14104d602640358643118a042c1de810706c20844059820e81b70504135867900d6190c36c810b041a041a017c02f09f9030e4d98849039101e64eb800f028218fc012826b083a02641c080b913b226cc3b0875d15062be4143835300d619340ff80d901ae01e4460800e80f3248c03c81991796028424186af136d030646781c8817f02bc00789d704d60094326806b039a018410d89d70282003c13581ff077a18fc414841d01320e0444a80bf0af61b5c3ba848b10360acc0598360817f275c007863f140a289c18280e9175102ce435833e815f275c007814104d61074598407b81461c0c4ec402f93ae107409e81f108da00bc1e6402380f6008c46e8581127d028e0448609060e022405780a3185e2ddc2d840af815e2c3c4eb40af860e02ac4f6848307760e844eb40ab83a6252c4eb40a38d6226544f6408993a211ec0e889bb13ad02060b980bf142901060e981d103e100964eb8025001e028c4a68474804b003c4eb841d028204a4020802513b2275c05a89b3187a1ae44ea8457083a07f40608589070202641bb8089079e02bc095833705f6120c3b480aa8083274c04080890082001431f89d70166248c3b482ac8167275c20e8408815701ec4234089801e00944ec89d7016a26cc61e86b903a6275422b86cd112a11b4135847d01560a7c06d80890ec6030c007826b004a27644d989d7016a275422b86cd187a074c44a846d08fa02243b1829f083a02cc49186d9042a085c03d8aed06fa0aba061c9d30fe203041c0807301320cdc10b86d8816b275c20e81410d5a26da059c63f001d028e00789d70c7e1dd2040c94d016901f64e781bb01e501ce042820480af274c3a28d1d1a1235b45a08a0b01450146007805100ae0c2c1c085e080af273c02b814113ad015e4e780731076015c007871f010e00ec4ec8261009628dc4e8875500fa11b40ff8249148d01f601d89d9001e012c4e78073107628dc4e8899500ae1c7c3d183a713ea275a039c9cf1606274402b871b0e3e00ec4ec89950c120a4a028c057136600ec4ec402980a200a44398cc480af015c007406d8ec607fc23681d3094d015e01d89d9139e05c402b87f90d62274202bc9d9139e05c402b89950ff2274202bc9cf02e2275434883a713ae1074204402980a2045200ac00f1366005429b89d8802b26cc4d889ab0052015c01489b313b2004400a865518fe10f45a1843313ae02cc2e984650f9a01b4053849100e6074c4e887550c1201f202bc9d311721ec4008801513b2195400b83130776120c4e989d708ca124402b81d313a21c4c3ca833280fb269c4df8293197900a64ea89b313b2004c00880150caa005c27083bb09061bbc62b89d109ca37846b68d09188603e463f843d136226ac6418d5901fe18cc5158c070c121d5409f866d134e16b411e89d71ba202cc012845b14420a4c4df80290c1a23fc329878b17e607b468f843f13be212c0408bdf0f5e2ffc6b9807d018503fe4d989d9011a275a07cc9b300762762079c42101c503561b787d48077003c025803a812b27644ca89fa80ab13f402a8aa081171fe44e84081817627046028c1d199101d668e8d09109604ca021c043139e09ac0b28afe80e318cc443405190da21bc3bd40359a1234746b68d5901de027c39c8891015a12d42f180e116c22b744cd8075013900ce4e7841d0fe500c6232874c801f002c00740258166049c2e94021801e002e005857513aa0084005857500620542010c9d90926260400189d9132615ac2b7850d0be1002e005800302d200cc012873f000a00c41d6850f0f36274423c89d50a5a275c20d824707aa0f9c01a86a50aba26041e7847d16260d5c2288445046200841e44035800a) (q (ReplayFast.packedGroup 6 0x27540608985126a305c27b87710882154c2de8af112660d1c40c894502a60b0455c83030f961f240eb4053930a301c664843f17e500a64ea8c19183626b4014868514b614ac3bd850b00b61eb2016c05713a6014c4eb804b000a320c4c28c0704ea00b4002839b083a24c2016c02d13a6261449a84f7102e16f447d8552805b2df401687550c9230e45f9405393aa05840bb80c116d6014a02bc9d313aa305c0258c83130a015c3b8806d027e2924324405793a627540608cb4805b012c5b5873f0e65001e47c88f10be1001600380050c66102420e89d6800f012c4ea808d000a002c01180b913a6261449a8de1182e2dac09e8d5919061d1468e800713aa0234366807f00f6274c0608985126a01b401689d7083a01b44ea80050016008c05c89d3081220641bc822b124500b601684f70eba110440b811511de295449b8a190b6e16f42b0402d93aa0234366807f00f600b44ea806d13a6030460b811f196900b64c28c0716fa268c09880c91ba2275c036804b13aa0234002800b004602e44e980c1126a378409e8d5919061d1468e8d6d17920e0411580cf1a1216b4425802d13a61d1468e804b190626145be89a3026234242d6884b1ba22754366807f00f624d460b8d5916ae045c02b852514b600a443c887110ea03645088bff01de04844c28b7d1346012c6418c070c9230e45f9405793a601b44ea80c1196900b66bf87af0e7200b43aa86e91276269c1bc8061124603a40408a0d02160d0437d8137112200ec0708b6115ba266c0778bff0dce0884065402d9ba235644e987451a3a012c6418985134604c468485ad10961ebc39c89d713aa1b3403f807b182e27445088bff01de266c56e8b61128600ec0708def1be2045c472840308020e1c295835314b600b40a6848c800f03d403285f11492120c0668bc90702033c68485ad1096055400382b90f1623dc4758337102e37c45ab8b7d0ef6232c4d18a0117fe03bc09f86491ba20482003c9d30e8a34740258c83130a033468485ad109627541c080a90d9a01fc03d800b017224d46f08d5902a62df446589a314022ffc02b80ef1256374439c800713ae04fc068864915ba324c5b080ac800f356407789d30e8a34744258d6d126a2754005807502420db400340ad8df6250c056415580ee1da44ff840882a72754366807f00f6274c0608985126a13dc3b884410aa604542de855915e2206449b411f930a274c49a8795125627540e1826510a6218c43389910fa103664c28755189102364ea800b01720232002c00b13aa008c5b583a701ea2f244c280cf017208ac1c08d6d13a624d46f08c17027a055c18583090ed211842f880d9149201ec03f80a902b205dc0b0852514b6047c5be800500c202043ba89d6800b054c2ff88f70aa60c042fb88d1090a00140a6815b031615144ba872102a9056e4e989d50182305c5b5836b0506014a0acc9d313aa0304005815906f60d0423a89d682b332d44e9415793aa008c1c085e10015055638b84fe800b27544e98935035606c426a82e50f06197c3e287c30009054e03f807b16d6275407a8d6d13a624d46f08145029b012c64189851346232c5008bff13aa00a46848c07019a16b46ac89d30e8a08f41cc8074828b261433387150cd5047e4ea838113a6261449a84f70eba2bc42de8553057223dc19b866710e219f408f413f96fa26146038c3917e504f600a8d908277274462c8374826b236c61c41338c122f72028cb29168a320c028822c825f05bc5ac412b847607fa094cbf3087d048668e8d0900ae027407fc73901fd031644880c481ff224406a40c5818a00ea06ac121007502b6070803a800b035400240038276000a051c15b02b2028a011c02300260c4201dc0ff007602b2093c895164d047e43d887506d61a1c43888790c890476545800282332d1c001411580960a544ec4111897a2762083c04b0d35008e011800a820315cc1cb40ff81fe12d2025c04b001503fe2f1803a8037006c4ec406f80de276207dc99513b1013602689d881f304644ec406580ca2762079c0fb13b103c652989d881d32a844ec40db9512276206cc44913b1033e55389d8818f0e544ec40c388322762060c1fd13b102fe59089d8816729644ec40af8e062762055c61b13b102a64c489d8814b23744ec408d89262762044c82913b101fe4d489d880f726bc4ec4079951a2762036c8df13b101ae4ec86bb105e07c202ac80714f2013c067814511aa37844a185b502a500762458b4c8037007400d80b900a9016e4ea87830c560bf444f861e8077003c01d80b902a101064e7816d006100ee00a89ce807327442fe846e8063003c4e7826b00b5004e009800a805f16244ec402380262daa00ac02f08da003c01189d9002600ec4eb841d00620e844988039166a248c51a8c75002a27443aa8a728073008c4ec808d13ad00be01189d913ae0234007802313b2004c4eb83a10ba611f4018803b008205cc59a8923018e00540e988150ae6164c3cc40238046275a012c23b010e01b2011c41d00f60104011808900f627544d98041005e003c36687eb124200e444e846d00f200942bf85bd0c4a222c4e987b70f6a15ec2c4893f082d009603d89b313aa0104366800f007211b41c0814104d602e4017809b004a28c40ff80d9154202fc080402593662754020807b0d9a) (ReplayFast.packedGroup 6 0x1264eb800b001e01244e7841d0c6618fc23a877512610146005800f139e09ac0a08cbf004a00c2024c051087a0124304809f00e62b6c02b843302660e9c038407380a210f402483b900c2027c4e982b702660e9c038c9cf00bf02ac00789f10ed225aa028c00f001618fc02480510156003c4f886130ed2273a028c60913a624d40288adb00af002c00783810172000c4e7826b13a6182449d848d00c22d54110809317d6084c3b185f501ae02ba028c00f139e1074319808f08ea1dd2024c00f001602ac4eb812d0c7e012400580ab13ae04b4008800c809302f40bc8b0d093e184c0d9800b001e1ea406e85d0807b002c007812d139e1d4451340398156364200ac2c700ad003658b800e80170034007800b016e273c0b8801504560754039841713ad00ce00789cf007a2982006c00f0016060c4eb84748017003c055800b139e0df400687690bc1003600789d7139e107405581410066034c07683588017003c4eb89cf13a210743aa806f013e274c0a0800b001a13dc30489350ee22bcc03b8293007218cc07186890091003600789d713a200341cd80b9139e274c20e809f00a227443aa89d30016273c319893b00c2003c05580b907021da404980e5160d0146019840f01da0f5448989b7079e11b423e89d5114e02940468071108d003600780ab01722df400589d313a21d544e7806f013e182449a8293001a18cc0b68173127604cc27a807106f208ac1a0400d801e27443aa809f00de182414989d3126a378468e89cf0006310c5f9843f0176020c5a78c5712f602cc61c800d1906014462a80630016275c0a0826b083a37440558d9116e2038c68486890e8a244c4ef860d012a27cc090400b801e273c4eb814113a6274420e800b02d6027406980df01c601ec0de81a1034a026c02f81048167003c4e98c07139e27440b589d7001610740a0809d01c601ec0de81a1034a026c02f83811419017e49a89d10c121d5427b807700bd02be00789cf04d610740a3407580ea1ba2056c00f01562f22024c04913a502ae00a89ce815315ec007401f801e19e42318085003e0d02014c0210051006e010801a80030084000405b8042016a053c0210a11029601080c281430084060405580420152036c02100d900960108024813f008407d4035804200d2023c021008d027601080f2812b00840784093804203a2046c02101b502260108094810f0084059407f80421e5a03dc021015d01e6010869080ef0084055402f804200ba03ac021014901c601082ea80df008428e406b80422b5a032c02100f1015e0278adc80a3310c4bd8051023631b46378c931386068a027c04f13a90086010830700ae0e042f04057802a273a026cbf3087e273c6038cc9158a268a014c509001e03d44238028804f2df461c8bf28037142456b89d7108e0e9c204400195ae142415489d7001e273c1358141083a00a44db80b500460f1c04286110d5218cc491801b0002029c0808577004d006e56b85090552003c4eb89cf0052021420e8141078e09ac01180b50d5205c40808923014e00044db801b0f6600bc2c280268037275c4e7841d15ae14241548141078e003c014808504d6008c05a86a91246029c0008611136e006c02b87e709ea1f94017804d127d015e3ff81010f2a24d4013875d0c8e1b1200dcad70a120aa400789351586006c0608ad70a120aa44eb800f09ea01bc0178541008e32fc1d380650c66015c4e74065818213d4017806f0a8201840078ac3181a2d5200dc3810ffa26d405c801b13ae273c1358141083a15ec0978029136e02d41e38041010a0d4c1a080a1014e0634073835a804f02e41c0835d004e039c086835280b72b5c28482a913ae003c319893308ea00cc4e783790a8201ac3ba89f7028211b4011803080af00c4043802880a701c4571404d93a624d43ca876105be003c3aa89d1092e01845aa403b9ba2275c46a894301d600ea025cd6d1762266a016c89b05b900a60a0826b16022312011c0870255004e04f8b1905b9002e4e781f313ad001e6b68d1d04ba027404f80fe8007273c0058003002602e40a8400393aa000c185800b01120e042f040038016000c00a8bc8800b1da417a4003800a27544e9800b004602e4014804d13ae10741cd800300a6206420483790456248a001c00513ae0e6c20e80f90712077c0d689d5182e001c02b800b0172274c49a8381019e120402582f5130a274c3198769000604740a484d88053001400580b913a60e0401480770ed200b417a402993aa305c002800713a600a4141893512560dac3c1811080a72dac4ea80f511ce275c1cd841d130a305c00386cd00fe01ec4e9893500a614940e1886310ce24c463f899107aa1f441c889d5024e02fc23e83ce80a72dac4ea80f50a12274c0608985126a24cc175899109ea2ae449782c310021134063404b80ee1da4204402d883a275a014c9d3000a016c02589d5182e001c02b8d590e8a347468486cd00f601fc0148053005a277c5ef8c83026216b4425876b16d601d44e9800513aa1b340328005015e0e040678119165a275a03aca5b0a4a04fc0498bff01de01d407a806d05d6206455c40759b0204f46ac8d6d1ba2050a032c07f00f624d45b580f5062a03f447984ef0289016e4ea8c170a16203c5ab8283015e0e040678c8d07be0f9463f405793a6))) (q (q (ReplayFast.packedGroup 5 0x21200fc9d7002a0094015805f00e6002c4ea8a85001a24d43ca806b0142007c00589d5001e01cc0508a85001a24d405386570a02273c00081410bea0f44021870f09a200ba00fc6ed0cd6142c30284d90f662064017801f197e0e9c000402b80be01cc00589d5004a003449a879500d6275c050805b0a2628643d98819005e007c65f83a70001006602f8972802b003c084805f13ae009400c803700d20c7c18e831b06960d0c18c801512e6003c0058073073609c40518a5701720e1421887610206026420a808f00c20fac305864a802b2754055800f00f6017c03b8039004a22340118d5919061d6c6e88de1002a017c4b9401596fa2c1c4d183691382018c6848bff005a090439c80ab0016003c02f803913ae09c46e88a5701722c1c146802b06d200540624037801608ec04880318162003a012c05913ad008e4eb805913aa002c001800f00f600346038c8300d6275c4e78bf304d6050421f80230276027c0378755011200941e883a7016a00c40df803680472754001800b001e301c03580351992008c4d689c308da00fa01bc11b026a24fa01ac04d00e5007e0538046801b00344ea401b80f6218409480ba8023003c5ff8c8302e2022a006c9cf001600345818c82801b002c00789d7003e10740a0826b0036276c5d7800d02da07341d281390c790036055800d0016003c31f89d70022289a00fc00b001e1d440b58b0d0c2606cc474401b801e02ac4eb841d003600141c085e08037017c03d80830006002c055800f00ca31643bb888d10c22ffc033863f13ae378401a805f00ee003c001800b00e600e44eb8d59083a05041358dd10c66014c63e803708ea34240778679003e0d043ba87451682025c5ac80410e722adc00d88910096035201ac03516b207345138011001900d6005805f00f6020c055800f00e6378449a806518b21ddc446886117fe019c31f80350ed20e042f04035801e002c039805f007201ec4eb8bf3083a05041358dd116e231f401b84750cf20d0455b87750db20104305801b102e00d45be804480cb003c005807300ca1d5404686330c5e18c43908087139e275c23a841d18fa18fc02c8341029e01c4299804880b302ac005800f017208ac31f812d161a12fc02c849f01ba1742046c9d7002f02ac0468011002e0032046c073001e002c4e7841d028218fc3aa8a2712460e940e689350272038c3058225021e0216039800b001e018427b8b548107189c005407b9886000e02f800280ef017c68e407380be274a038c09d0dd1017e4eb800f0016273c054863f0eea017a02bc00f0246002a014c00f074a0e8c1d3806b139e289c04280290015) (ReplayFast.packedGroup 4 0x18bc1d3808700a1001600d8011000a002c007807b00e627544eb863f007a0034603801519062fcc21f8009027500160038de1000a0e042f0400981ee20d45be81350012244c3ae872f014200ba00ac00b1606273a009c00b001e275c6f78df107f20ffc200801500260064641401380ee00e403d807313aa37440008d6d13ae273c6ac8def1be2100c48c8aad0e8a2fcc21f80bb0e9602b468485ad10961ebc39c89170802301c0068bd9199227045ff80130276046c037875500fe30e4024806d00ea2df401086c713b100660838033156d0056005800f13ae273c0a0827100ba18440b5823b0122015c525807d024a00c2009c9d500be00e403b8d59000237bc4eb8df10806246455680ad1a1235b41638d731596052c01d40018002273c581800a800301cc00589d5001a01ac4eb800100e6002c4ea8003001e273c00689d703a600544ea801310d201ac236852914b5000665f8029000100560008adf07460e945134013939e01dc01c805f13aa003c03d8d5900460094603888d002a00d44e08dd11906018c5ff824100261ce400c89d705fe007c015804900c200343ad883b0102009c01c800f0156002c41d804906d200b40278add018a00740a78de0804f0b1c02a8a87004e1762016c05f00f62df464181130bb230e45f9402b8ec2)) (q (ReplayFast.packedGroup 1 0x17c01c80730e8a005464180ad1a122fcc21f80bb0e9616b442589d7139e356420e80130002374400289d5000600344eb809f00de005c03c86330c62) (ReplayFast.packedGroup 0 0x1ec03b80ab001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49000002000080090002000000004000800089004000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49000002000080090002000000004000800089004000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49000002000080090002000000004000800089004000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 74, 84, 87, 91, 107, 122, 157, 172, 175, 187, 205, 228, 231, 234] 0x49000002000080090002000000004000800089004000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
