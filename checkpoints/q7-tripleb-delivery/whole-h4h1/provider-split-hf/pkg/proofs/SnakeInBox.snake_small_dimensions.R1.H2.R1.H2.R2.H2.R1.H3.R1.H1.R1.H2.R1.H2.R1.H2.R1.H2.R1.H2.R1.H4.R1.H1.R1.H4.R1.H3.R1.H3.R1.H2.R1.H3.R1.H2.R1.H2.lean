import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c4b857)) (.fork (leaf 0x19226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de33c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb4561234)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c62cc51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc53897) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x18620c21803)) (.fork (leaf 0x1da2b44682d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc4d82302)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xda17426845) (leaf 0x5602c)) (.fork (leaf 0x1762bc5588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x1422644a889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xbd5732e4)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1131a5) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43685d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x121812)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a432829) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023c470881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb8569236)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10616d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023846f8a1)) (.fork (leaf 0x14224446889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235462895)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc8589310)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d452895) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233448851)) (.fork (leaf 0xea1942a835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e2744d88b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc157b2f4)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6384f)) (.fork (leaf 0x10416f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10215d) (leaf 0x1de3ac738e3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be35c69857)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1be2844f89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x122894)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xda19426845)) (.fork (leaf 0x1e22c456891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61cc31833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023fc70881)) (.fork (leaf 0x1d22e454889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4b893) (leaf 0x139842))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb6565234)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b43282d) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12223c46889) (leaf 0x13583a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e434859) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xc6d8623e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235464859)) (.fork (leaf 0x15e27c4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec59893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbf57723a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d639c71863)) (.fork (leaf 0x1a62cc49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xce595242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0x104169) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844f89d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x85)) (.fork (leaf 0x1d62ec568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xba56d236)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3985b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17a2744a88d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xca58d240)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a23346588d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x16629451883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4780f) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2d452835) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xf21dc39857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2c45682d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc357f23c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c43786d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239452865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c4b857)) (.fork (leaf 0x13224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4781f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae31c4b857)) (.fork (leaf 0x11e23445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1722c454889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb5563234)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b42682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11218f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc598a7) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c64869)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11f88e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646a859)) (.fork (leaf 0x15e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239434865)) (.fork (leaf 0x1e62dc59893) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11d80a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a625c49883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1de39c678c7)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be3646b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xcd593242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x20238460881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de3a473867)) (.fork (leaf 0x111197) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb956b236)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1141f5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120890)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d452835) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11e88c)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de33c6584f)) (.fork (leaf 0x10a16f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae34c63857)) (.fork (leaf 0x18624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd159b244)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1101c7)) (.fork (leaf 0x1d21e434865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xbe15c27847)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e470881)) (.fork (leaf 0x1762bc568ab) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11b806)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc758730c)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x79072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc05792f0)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c658c7)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1b235c6a8d3)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcf597242)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4e821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x87)) (.fork (leaf 0x1762bc558a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1722644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbc5712e0)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3582f) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ce394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63bc758cb)) (.fork (leaf 0x17a2744681d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcb58f240)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629c51883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10f1d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x103163) (leaf 0xc3d802fe)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c436869) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb355f2bc)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c63857)) (.fork (leaf 0x19224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822c457891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd2d9e33a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c63857)) (.fork (leaf 0x1922a444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c4568a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb4d62234)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43282d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x10d18f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a473869)) (.fork (leaf 0x1422744d88d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd219431845) (leaf 0x11f80e)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc35863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc59833) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x5702e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbdd742e6)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3446788f)) (.fork (leaf 0xde19c2782f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1171a5) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1be35c678c7)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f42e83d) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x121892)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a232463889)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10914b) (leaf 0x2023c460881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a16d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1101e9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x120810)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12681c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b45288d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11e80c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6584f)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10915d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd0d9a244)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10d1c7)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc60881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb6d66234)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1da3346288d)) (.fork (leaf 0xda1942682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc758723e)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61ec35863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2e45a895) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc2a835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x72064)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbfd782ee)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c4784f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da39471865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1da3ac668cb)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63ac6586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xced96242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422644b889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xbbd702de)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63b47586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xcad8e240)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0xfe1dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1622b44682d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1762744d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc357f2fc)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1722a453889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea394628a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb2d5e2ba)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c63897)) (.fork (leaf 0x15224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x140850))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 5 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21a432829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0x107607262))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1d22c454889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb5d64234)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43284d) (leaf 0x12781e))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6789f)) (.fork (leaf 0x11318f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43a869) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1d239c54869)) (.fork (leaf 0x13a26c4681d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc658523e)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e2444788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233464851)) (.fork (leaf 0xea1cc32835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x6704e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11d88a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a626c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc3b86f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xcdd94242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0x102169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4e891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x114197) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x16228448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc5a8b3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17a2844e81d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc9d8c240)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x14e29451883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d44a835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b45282d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e32c4784f)) (.fork (leaf 0x10c16f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee35c69857)) (.fork (leaf 0x18628c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578a9) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1111c7)) (.fork (leaf 0x1d21a432849) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xde19c27847)) (.fork (leaf 0x10e1b1) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x15e2b45588b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3344684d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc7d8830e)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b23544c859)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2e45a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d42a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2744d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e32c6388f)) (.fork (leaf 0x10116f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1d239c728e3)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c69897)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x122814)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d234464889)) (.fork (leaf 0x1d61b435863) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d439865) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1b22644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xbcd722e2)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1d6394718c3)) (.fork (leaf 0x16625449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1da394668c5)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcbd9031e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c629c51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1111d3)) (.fork (leaf 0xee1cc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x105163) (leaf 0xc4581300)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11a804)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15226444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x123816)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147450086c484f309e4139828888770ab432586950c8510be19683290539067e0cf8aa2883f1dc420a4419910e2d944454415912e224414f43f7906e284c44143f592160fd21f5c3eb11ba0fd6487829e87e303e407d829c87df22cc45b829687d72aa446c822d11b90f8e7a28f5485e70bcc6ca43d385e6364a1e8c2f31b210f3e1798d8e879b0bcc6c642c9859232aa1e4c2c919510f161648ca6877f0b2465243bd8592328a168c2d119390eee1688c9a874b0b4464c439f85a2325a1cec2d119290b5616a8c7e87370b5463e439985aa31ea1cbc2d518f10e3616a8c7686ff002c637437b85c630621b9c2e3182d0dc61718c1486df0b8c609436d85a62fda16dc2db17cd0da616d8be485bb0b745ec42e585ba2f5a166cbc905ca0b345dd433985ca2eda19ac80513450cc61ac8346862f2a8c3748b390dcd0c3e33586e6861b1bb432886ca8607018c14442f79b4e36a440342f39b1200046c542eb8eae1d643ad875d053e22a44568ab88337066c55142e995421b2c59786c885bf284c4d642d797de2fc4048c57d01222aa216acc73055a31d2168cc910cee324a165cc8115ea320a164cc9f05623282163c5bb15490b1662f8c5d15da30ca06fc0db1891002e0058c591892045c00582e105c6316406f8c09183230ac00582e305a6316406f8c5b187e31046198c27182e0ba46034117983a2bac60f40df98922ffc5708c0080170bac06f82e318360b8460682df17fa0b6c5f68117058e0b2416582d1058a002c7a98f5116f9002e0058b8a858b0b145cc42d185aa2e8a165c2d117610b261658bc0858f0b1c5e8411785ae2f7a06fc2e305c20b4c16d82dd185e30c460e8c1f183230246058bff17f22f9c5ec80df059a0b245dc8bbb176a2ea408b8ba681bf2f245e180de85d70b8c17082d31886311461982e71856306460582e997ee2fbc56d8bf085cf30cc60e8ae7183d0b961728ba5054e2e9a172c2c917510b8e60782af18210b8616982df17f50b4e17082e305a60b341648bcb179a2f145dc8bbb176a2ea408a8ba685c70b745ed42e185b62fa216fc2df05ba0b5c5ee42df85b62faa16ecbd300062f5216dcbe105562f8a16bc2c705a62f3a163c2cb058e2efa165c2d105962eba168c2d505a22e8216ac2d505ae3d447a78b7a85af002c5c442d5858a2e5a169c2c7059a2ef2163c2cb058e2eb2165c2d105962e7a168c2d105a63d3c7a68b7885a7002c5c342d1858a2e52166c2c705922eaa163c2cb058e2e72165c2cb059a3d347a58b76859b002c5c242cb858a2e4a164c2c717360b241658f491e8e2dca165c00b17010b261628b8e858f0b1c1648f4b1e922dd2164c00b17050b1e5c882c595362e32005ca9716fd00260048b2d00150b0e0048b2b00150b060048b2900150ade0048b2700150ad60048b1d0015001e0048b05001500160028ac9000d0ac60028ac7000d0abe0028ac5000d000e0028ac3000d00060008ac100050ab60008abf00050aae0008abd00050a9e0008abb00050a7e54e8a9915690a7654d8a9715650a5e54c8a9d15610a2654b8a9b155d09c60058a95001109be0058a93001109b60058a8f001109ae0058a8b001109a6542800a84cf29c40054265945a002a131ca2b00150986514800a84bf2894005425192a6002a127c9510015091e4108006848b207c003423d9036001a116c819000d08ae40b80068453205400342279026001a112c811000d08863e98002843f1f3c001421d8f9a000a10dc7cb000508463448006841f1a1c00342078d0a001a0ffc683000d07ee340800683eb19fc00341f38cfa001a0f8c679000d07b631f800283cf18ec00141e18c72000a0dac637000506462d58006831b16a400341858b4e001a0bdc5a5000d05b62d1800682d7168400341698b3e001a0b2c59d000d058e2cd800682c31664003415f8ad2000a0aec5670005056e2b28002828b158c00141438ac2000a0a0c55f000504fe2ad8006827b1564003413b8aae001a09cc555000d04de2a980068263154400341298a9e001a08ec54d000d046e2a580068233152400341178a0e000a08ac5050005044e0038503000904160038501000903de00384ff0009038e00384fd0009038600384fb0009036600384f90009031e00184f70001031600184f5000102ce00184f3000102c600184f1000102be00184ef000102b600184ed000102ae27380088153138c00440a7898a0022052c4c30011028e23e8008814311ec004409f88f2002204ec39d001102561cc8008811f0e5c004408b84e20012044c26b00090206134800480fb099c002407b84ca001203cc261000901de116800080eb08a40004073844e0002038c225000101be10e800880db0514002406b82860012034c1410009019e09e800480cb0474000406382360002030c1190001017e08a800080b3044c000405381660012027c0b1000901360578004809702b400240498152001201dc0a7000900e60528004806f028c002403580fa0002018c07b000100be0368004805b01a4002402b80ce0012014c0630009009e0188000804b00ac0004023804e0002010c0250001007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b2c55045218d8a2a82275c9871555123e51d8aac873325f45554371891e2ab216ec2ab0ad5045e3c58aa4801300242754047808e148455040bb873202ec63382c518ba317c634861d1892313461b82dd183a0b1c60f40bb8cf20dc462481170cf202ec16e8c3918420dbc30f82d706d20b94320833917662b345da4117986630dc08b82dc8177307405d8c1e8ab7392c2ad8e4c82e305c455046818186030414443678f2615ec2f3434986ce0d2233fcce30dea339233ec92312562ae2320c641178d0dc61b88c50895b12b478e467b895a3c6a33cc37118a50b5e16b8bf28c3f187c601466f8dc22a8a332cef9142e3bea16ccdfb05b237f2306c2ab0c19198e699875f1a69198672589111c99197e69987651a69197638081c3053e001414e465b9ade08646b646599bf622646fe4649924a2ae2322c34515ca0d3a303c4150c0e0a7a0d1c1a31545170610c87ab1546118c02d819a8a171eac55144e986962c541a2437f9556090425883d686ef24344848ab886e70d4c1bb834e86db117c0a6843286831a5434d829684332a9410c87b515450cae2748aac864f2a8c33a856085cf2a84096820902e10b8e098813d10a10b861a0891115510b5635586ad052d0b4e55583a7086e0f5a097c2a70a1504b6096812f15410b4618c8e368597209c4fc885a8593019403b828881eb19b43ac874c81bf03bc56f80f481af0cac1938ab680170b2c32282c905a20b6c64782d506e60db400582d305c20b8c6378c5d18e2307417380d7183e317c2e08bf081af2fdc60580df183a31745ff80d681bf30646038c17185a30fc06f8c5486db0db4613837f058a30ea1b9c37f058a0dcc61f8c57001631c2322c62519710b2e6668ccb0c8a32ec1658cbc8c8b0b6c64583bb07920e6e3128cb685b70e6c322837118ae0b6c1b98c408c8b31b41b88c51189231ac62f8aef18b90dc616d8c3d18760b9c16ec2cd18450b6e166836d18510b361b886450c920b6c16e86410599192616b8bf48c8b187c6024641978601745e2463f9af6001c6be463d9b6a00146db463b9b8620ac6e246399d0a0e4474144b39dde280c77844ad89663c642568f1689672aac2598f1909523c5a259c4b3155918de79a82c31e6d0dee79e80091e7d0dce1b68c2d06f6187c1708c0886db0dcc31b82d706d918de30f8c068c4b32b455286af195d188e33a87ab0ea1188655181ab00a2067a101cd33040634d230fcbff01363002308cc5d18be18c4315829e8c1f37d47048e0b1bf637f46f78b1b1bc9118633a87ab08c11836043807e8c170abc14e4609875208e41f0428384a60a0c11746078fc6216a2fbc93712622ae22fac4a9146212522f9c75b0eb210522ecc00104f617622f7c88d110e08a4295829e8b9f226c2e745db941a27d44f745d9846e08ba2eac9c51359174e76884091da5173e44f829e8b9b27ec4f745c98b62144428545c5904e16ee4fc89ee8b5f2aac4c18b61130916ae2d2877308f516a646b8aa88b4f2a8c2b081f10dc516963ba8777082900ee7258e4d065e24b45544037855600dc041807e806f00dc01d81ea895312a42d1c4ad1555124e2498aac80f70c6c03d831e8b43257c4b082968b3f1b1c55044ad948212b4556459d8c2e0a7a092caa1029a2a8409281a702ed166e4198835052d017629e805d15451666555843907520f5a200c40108060a722cbc3b9076e0a222cac435087a2ada2c9c8a711620a7a2c8c8d9155116164bf8aaa8b03286c2b0457d8c5a18bc55c456d936e26cc4d889b5053e189c2b4c6291571159e76889b91da51596494892f053d158e4948925125e0a7c37e8ab88ac31b7c551455f8c6618d455c45578ae2178a2a8c5510aae136455644b39e2e3c642598a451551157620a829f0fae21622adc91f12320a7a2acc4b105f1155e2a88a7b154915563b58ab88aa726ec4df8ab88aa3008401183810689153e4b38965052d153641688528a97105442a454999d233fa2a3caa50d1a1e2a2a2c8e11551150e1d184ee8a831ee42c48725093514fe0c2816d0bc114ee2068ab68a732a8c0d28af9033d14ce4d38b651355079e23d8854836b079c0da45258c9a190a284cf03056e3c12123c169048d141e1d38494865f392c1978e4c8a0b3b4476989c5138e0a7a281c7951549140614f87e311c113fe34889ee89fb387471944fb9d220ad474944f39e4613ca27cc7e9155513de1d7848c89eb0e9c24744c189823cb2279c4c11e550bfe17f8aa889e326cc4d88ab889df129424a44e9892a2c0c2464225844a089c42844e795421e5427442438486139a276c7590ea513a634c81f489cf1fb455541f595421b1c0fa86c489c716bc2b544e18e2e190a26fc4ab0925134e52d8ab8892f299c24b42ff85fa2c2c17f44cd9546117c0cf44cb9da2101476944b39e2e12cc78c44c9911a2ce444544c790be21bc42a44c590a62da442844c392362ae2260cf2705823ca224dca5f092f19d43a4449196b61e2a243c895140e21520dac1b50d8906960d28aa288fb06140fd829e88f7224c44a8ab888f32a843628b530d8508b60c68415053e08b4428447787b62c2c1ee447392820d1a238c18d048f091c14f4467910a2da444143eb87d62aa2230c72114be1d22097c12f0cb22aaa22ccaa10f2a1a64222445389222ab2228c825089f1f7442944459542) (ReplayFast.packedGroup 6 0x2fe05e80bf05111ffe05e80bf07691fce14b869d025d1fc633687508ecf2a843438af302f10ca6554823f06520c023b0c4150ece1d823f7c1cb03921dc23f6c5830c2a184a3edcaa314360c9a3ebc513025d1a76350869d052d1f560a882888fa715b43dd851702e91f460c681910d6d1f3e28a812e8f9b04d408f47cb8242052408f45258d2614923e4c5770c2a179a276c66d09d91f1e14f84150ff622323e2caab09d619e43f287c38caa0a7a3e0c95b12ba0a5a3dfc5830eb61ef63a98b510e9d1eee4da89b7053d010e55081ab008605ca1bfcaab0256112c120837f163e0f523dbc03d017e052c01945438a862ab23dacaad09561c8c24947a9955a12ac0e584928f4f2ab425381c906e11e6e11c822e8f17069c0d5842e876b0ed41d982888f132a84225812b0f0305bc57d81708ef705e43bcc1a703560a723bbcaa1041204840b847758b7a0b721b5c36b12762aa23b8c28d051e0a223b0c47b0ec210523b2c7ff0d511d7e110821b13451d1e72c8e5b065e38fc7108e2a8da73acc76243cf9d4a39e41e746d19ca23992366c3cd1c811b2e7138e408d93389c71d46c79c02385217bc2f71bd51b166ea8dea8c7f37546f8463b8c7e18ea361cd391a991afe69c8d5289bb1374691465d9a1e348a32dcd0f1a5112ce2598cfe871b0e3466d46419982336a31ec38d19a918de6608cd48c4b18943698e528c4b0f343688e3c879b0f343668e28879b0e7c3658e16873f0da432d8e0286d30bdc31e8dec85ef0bdc1b4839f079a367a17bc2f71bad0da631283690d923592312c5090d8e353a284c4e10d8a34ea270c4dd0d86349226ec4dd0d7e344226ec4b30c823402259c3bd0c4a33aa1dec38d077a335a1c6c39d071a330a20bc6fb037619721cac69d12ba0ab4338864f09c10a4e1ca82928777137420b41c789ba071a166c2cd07750b961668c4d05ca18dc632439d859a0e742848c4e895b12cc25646dd89661b7236bc6d70db91d167678ee08e873b3477047419d9e3b7a39fcecd1dbd1cf67568ec08e673ab475f47319cde0f4a394ce491cbd1c9e7238e5e8e4b392472e470f9c8e3972386ce1d1c691c266fb8e0c8e0f37e470647039bf2383a37ac3c51bc10bce6ac82f28dd3356c17946e79a5e3512372cd311a8d1b8e6838d1a8dc3342468e400b801633da1e4c00b19e90eee626839c859b0eec1668c248777308461c437b9e5e0dea1cdcf2f1e6502ee05d8cde867302ec66e400b8176002c67042db8672331205dc6e107360f241dd80bb05b63232370c33919911b7e19c8cc686f73cc41bd44c19e4a1302256cf1509591b7678984ac8cf73c3c33d44b39dda12ca36bceeb0965187e774861e8c733b9c30f43d39d020f4a1e8ce7f07a113ee73e84fb0c723a2a27dc4fb1d311b4e71c86d19c4a1b3670986cb9bfe196e6f4863d85ee374a1e2cda507890efe6d183be874b36841d2463b9b3a0e7a17bc3cd0c7618f46cd82f71b5518f631e8db88c7718ec6e342f39ad60bca1cbcd69072d0dbe6b3836e8c7f358c1b443cd8d920f3431f8d610cb635c231fc63f1afd1b266a586c79a6e1b1669086c39a1a1afe67e864199ce189666983bd871a32fa1cecc6305c90e3631b8625077a0e746428c61071918963128cb08c6f312c284cc2118690b5e5da82d687c72ecc16b437b87c60dec31b8f3a86f70dec7a143e387c6142431b8f388a130dec7a044b38a123c042598ef68a131424785461f8c3e3bfc2598ef48c3f142478443d387a618e474743d389f63a721e8c3d10c723a321e8c4fb1d350f3e1e786391d110f3e27d8e96878b0f141e782f71b650f3e31e8dc0878b18ec6e743bf877e0f1417b8db0878b18f46df43bf8c7637321d2c3a5077e0bdc6d743bf8c7a36f21d2c63b1b950e7e1cf83a505ee36b21d2c63d1b750e7e31d8dc885e70bcc1cf865b1af10e7e31f8d86872f0f4c1cb865b1aed0e5e31f8d8486df0f441b7865b1ae90dbe31f8d8286d30f3c1b4865b1ae50da631f8d8086730ce41e280bb19120e9219cc62519690b9617283bf073e0e5c64342e58c4a32ca16bc36f0c3e0b5c1b482e5067219022b1c92d0ac519267258e4d007619222eac7fb0ba91af61c084e88b931cfc39e89a280ff0aac042807e8b030d641a5438786960e1a141c001050514f602a8aa30a7a1602283caad094a141a2bec2a70b91149615685248adb26c44d9857d0ad91aee15a892312a9155e2db855689c7253c1a242df8556138a12dc25904b60b7a186c30d1541100e18f8b1106410c761918adf063905d62f28b3d0bd5051e15884030266069c093814682e72a840b98af102e906d60da8aa088ef11dc555449189222a9235cc6e3154512362468aac892b125455646b7800e1f12358c6e715451abe3668aa085f30be455446a980021f5234fc98115550b061608a7289cb001441142c3858613922d6c2af0b591a5646d8aa8845f0004117468f91ba2aa2345c2b512a90f5e1eb8aaa823f0ab408f42fb85f62aa217ec2fd15510c061808aa88d130aac03f4033854e00ca0d0c1a115450f7e1ef8aaa87ab0f5455543db87b62aaa1ecc3d915550f761ee8aaa88ff0ac40a342b7856e11fa0cec19d154505e60bc8aa08d0f05cc550416f82de2a82342c175154105de0bb8aa08c870ab43214223800e088a341c983155519e64c28aaa8ad7))) (q (ReplayFast.packedGroup 6 0x3b6c522ce6b1d920f44520c9d31d7528ee22f819a8f9b05543e64a3195520c0456c82fa945f1eb43a44a2b94562aaa516c7930af6178a515c69f169213aa514c003066e0a72230c09b08c1289e001829e944b200c3544a2380a2272a50ecaa303422b440d14a17841207a2507c02f00561a12505c0ef007203aa503c6591c0927fe07c809701e127de4a0834e8b3b338c67281bb03860a7207fc6150b3903f607e80ff156d261e045829c92f32a8432b89fb0a4113d655684a509e916d62da85e68f9f16fc34b85310f9d24fe158829e91fb0b1c08b486d926a24fc55c466590da199447e486d955619947658745130e21b2456c5b3022d21f63328979115a382c70d8e0510f90b6e1f18cd115462a8465e88eb05b6336467649f58cca21b2398c9790e610f3e4568979079d13ee4bc84fa8dbf0f8c36f463b87fe18ea1d2c3ff074914261f182d70a12354a1dfc3ff077d1bd61ff86f486730f8c19c49f187c60b6a1c6c2d707c60e3205dc3e301750f3616b83ff07c60f3471d436987c60ffc16b836885ef0b5c1f183ff05ed13761f182d709b913861f182d709c10e7e16b83e307fe0e7c70a463d85ae0f8c31e49e385ae0f8c2848d4c89670f8c16b84b2877b0f8c16b83bc873b0f8c16b839c858b0f8c16b82c48dc7002c37146e180161b82366c3e307fe0b5c36646d78cca1b5a256c66509591b7633286dc8c3f199430f46398cca18e239ec8ad0e791cce456873287a325e41e843d392f239c41e949e1915a3aa24e9c8ad1d551fae2db85b9052d090e3f5824315512746555829d080208fc1ec402d82e200b40bb46a78b621a9c3eb49cf88623b8a4e6c29f0f761fec4d448bb900222ea34ac69516ba1a3a484ca3d12111abe55086af1692167a4e5c19d15fa06923c4caa1008a08243c449c98a6e286c44149bf9a66080469a49a184f609fc144499f86ba0d2a4caca5f0cea1d4230ecc5f0c3a3172172caa91c460cbc17249878ace3b6a4c2c79d0a41260e16b83e3077a1524259867f19a1260616c8def1ba237624bfc74b16ae1d22166c7ad0e3e0b32131c82510520a5a12fc25f04c626aa4bec4d9155a29e45524971904e27ba1e4c27d06c20d1a005c3e3079225f4667897b12e2002a4bec339001525ee4758cba915b3a7c4b48ea087c732040968c8285af0b5c28f83e287ff0ffc4568aa892f339d44a08e7292e30b6c05d496f8cfe32f24b6c43912ab04ac0b84953955a12fc2a1408f812a023c18f484b912e212a2d3c8890b4e1052114c229135521fe43f8aa292a30a5c2a786730875015e02b8944929f29845358494928b00f4019493d9676179249bcaa90fd615ec2c84931812215ec17f492d88b610ca46fc9f911bd24ae42c885b0a3e280c0b842df8b120b7a491c805135d11e65508a090cae11e248fca0310a9247650c8537110508ae42a822b10a5246e12a822e923327e45554139827a04e42f042298452268a48bc28512270df432249118336017c3b8490d80d60a72376caa30dda19a418b48a7882a229a43ece191c62390c43e490b882a0a7c3f2885a92132564247490794be1fc2450c8a110b5240e55086ed0ca20c3459986ae91ff1bb414f48fd9d961d1443688fb9db63b742658ec31d8d1f663ec86a891f33b1c76b41b399c606cc67248f79a661da469a48f58cfe334431b48f399da33bc4758cbb0c6d0b967158e3f1ca90b362c48748858b0b3416282e484c3098455c48ed9bb237ba382cce30e0a3392475cce3035e339219ece4b067a3932474caa1053a1de402087669073225c41c48e7954619ac4d5820f0d61238675b8ec691bf2aac5008a030a8a2a8246ec09b0e9122ae4558aa291b70e6c1bd48a995460c9c33a88a891b3338c3808ce491af342c68948d5954619a43a882070d61233e01e8766919b059414f48cb825607a228dc8970a3501ee079807b07e123160c2876308f61aec55c48c39a661db469a48bf804e22f601181708acb392c2b28e4c8a8b04ac1ee417b8a8a05ec2c848bb8fba1aa245cc28705020a22458c88716c62222457cce30df63392456cd97048636621ffcd970fd636621fec3ff07f922ae33a8a15064e22a608e86b090fb1ca43a387311cd61ccc1e8887c91171d5c44548a7853e181c3f188a1966621623f8c7590fe1227e3f482ca913b190c14b489b8b421712445c75d157122167218e5884af095c11747f9882a0a7c3fc888c91030d741a3456b8a4204dc2b5487f942a0c9a43ec73f1d5621b443ccebb10e73b2476d486f900a284c44642e185c20a72436c6d70c72130433d839b09e60dea1fec3fd156d219e3ad829e90c30d2c58b8346909f344c693483990722d8c425451b8a362122426ca0110a9212e2968a1911112126500883f90aa2d7442b48398a5a286444348378ae60b72418c415053e1f9416548238eb6161c3a7480b8a322154405813d167617a20ffc58503fe13aa410c51b10aa04fc2cf450f8a1e04ba40fc6690eb21d42108c21103e61d4240ec9f910371fa4429813910b5140655483eb07ea15e428048198a32185c2f44817955627e44ab87c4902b12ac1b8481388720db2408caa90fd229442c8480f8a3a2824429480d92721474406447d8c2e11f2406c57b0f3a178a2d1c6750b1e299c3a444b5896a168a405c13d027217923e2caab0f761f12404c7910a8d) (q (ReplayFast.packedGroup 6 0x299c54b403f807e2bf25c1c12b094e0f5a5c0c68106890e7e1c0834486d32d6c7088b3506d21b1c5b9839e96ff1c643ba4b7d800e2ada5bdcd3f1a1619725bcc5dd10a52dde5ad8b350c7a15244bd84b296eb07e455b46bf954614dc50c86b88a47148c28743898d7e0dba036c08b00da0a720bcc389001101a6035806902f12dce6f28a7096df3c7c5348f208dc32d6c68286e096d334b45304b6794f22ab25b2c5e7166217aa171c2c707060d12100c2e3027a2dac42c41fd840207f414e4b6190560b1c1a2838096bb12fc5348a9696b733e43918cfa96af2ab425283708e471c8c5524b53955a135c27a4b15962a231258ecaad163a123257bc3df15ee0f6a017c02f05392c4e49c8b1296173b1c72a8b0a967f0d8459f4b478ff62d1a5a7ca411d9113fe50084fe969b2aac4da84ea8fab2aac12082d282a7054c3ea4b498d8618ea5a3c53511112d0e3fd888896832cd433f8aa10b3a041c53f4545874e129c2a24b19869a2c641a54b3f870602e41a64b3d8b3622c259dc941069d0e761ce8b35983a0b1c60f4b338dfe37ca596caa912722cb2597caa9069e24ec596c57b0b51151655584390a892cae1ae8b2981720d2a593c82d105e0a5a58fcaab13f213aa58ecb2109251c6638b8719052d2c6e33a8a1504512c5e1d388c4962b1c8c552461d89ae2b1a1cec39d058a18746244b138a26216241eca1512ae27ba41dc83b107a178a321c6ab0c852c464d48b6713552a06096812b0b09168e3dc85a2927f0d545404929866e24a449f4b0f80ba03ca201c32d012e100a586c36f1a7a3542585c4fb1d6d2c1e17284fa935f19d44d742f982460f5a026c2f9009a0c021b7c8bb06dd18ee45d863a872f22ec1cb46e991761ba2179c8bb05e50da645d836885ef22ec17b439f91760e7a582caab094a0e8c1ef493f927e0a72580c24b045d1d1676183c51d9219943a28eb713ea3ac42b38eda95fb030c02a80328943128416140498646012418d4af98a3a2a82521c9390a3a178a247caad148622d4247407f8396026403f4af58cc238da46bcd4114c2198c46b4af189b229e424a4aef80b6037a4b5ca0312d625a41eb470b99c61c2c6724aed89460b0a575c9a316de26921f3c3e71d851b4e76b8ed90ace3ac436947979da23b4c4e38ada8f1b1e343cb8ab895cf144414b41ef800a0a7a0f5c1ef03d6083404885e28b2737ec2c98dfc95c719cc3214ae194f22a9235dc6290d752b7e31785190bc118b6313862d0a0922ee6af820d1ab902ee45d80bb15ba336205dc0bb19e12b766718ce519a22c046674adb9da21f347694ad98b721f5a56bc0d501a605ba1cccaab0cae1fa41cc8b6f0b092b563d58aa48d3f29e455246799542011c1048178849b0934117405782a6015a2dfcaab0d3e2d7c33c45bd8b7a16fc14b4ad3835a06a455b4acf8ae20b72566c391069d2b264158346958f0df45394ac5997a19045508ced19de23ac667863695870e0c45c834494e709d45394ac194d212fc4d14a33954614dc5194abf89f6245672a8e570cc238dc364411d9542145c08e44c3922a130a348ca1511fe1a443754a978cea28544d1411d823a1aba2bec0b10af92a061af8ab694e70d641a7480f8fbe203a519caa30f720c9a4e9c5770c2a17a24ccced70c3d15f61a0857c923334cc0fe8d34918b2ab425383708dcb1b9468f8d2a8ed717940b585e28923124426c8aac8e7b1efc20c84150ec219b43a8899b1332119a399c76b11890f4e1e9873c874b0f4c399436f86de0e9219cc33919e122ee05d8cf28e7b274c39e43c593a63af21dfc3bf07fe0f146f1479f877e377a37fc3bf1bb90f4673683d08dfb0cbc55485650dfe1bf4324420d841a1e7c55048ad81c22a5a1dac015076903160628a7290132a943d888ac80af02dc02b423b904a22ea11ac235047608e448c885a8eeb202455245738e3215cc3ba44ef92c62ab44ab896909de2aaa353c82f0d4d25460638950944f015454047cd8822289a1d8c3b10f991a5634a8aa89397272c55146938e2e192c3498642895313642548a330925190636f8640957b28041154abb8fd2111e4fc88528883111c2208ab6956b2ab42cb83709567146442c4ab18b2e08ba484caad116a29744844aaf854e0a5a553ce6b07a12a7e29b8560953b25a44b18370952f2a5c55543b5876a246a54dca01153314744294a978f76195434f4979954214444bc4a958c9e190a353c52f0d4d2a4e114829e952322a4473829e951f0f641ef812d14061482546c951052d2a2e1d583ad05112a26286812e92a302cc057871312a12a1e4ab84f104b52a163f4880e950703c456880f28e631cc43994a81816e052c4a24a7f877a12cc2a488eb199d278672a84fb93c239a427d4a7d8bce2cbc2f448ff8de223fa53dc71f0e3a0a5a083cc5f18ba041a539c5a10fc21aa2538cdfb163637f2368c6d1079d104e4c6841294df14dc44348f38dbe334466c88f315450fde40283f694db1d3c5a6874c866b284c19a404b83d2012c0f74a6b9a3e198c6938d3c930b2a8428e898490f318e44e9887894cb3b6c31c4a6394161de232fcd331a6a197c3b78ab894c3350c68f8d2694b7094c3cd4a578a2204ba29dc8f711860a7a0e0ced11da6174c29d41bd837a070455b4a5581321a22529c0b5016e0a22513c40f053a27145134a4d9cb2) (ReplayFast.packedGroup 6 0x36c62480c10172030c55282c51a9230cc4798b9d1a321b941798d1f14d20b7c33d8d2b0c22235c5bb8d551a2a0e5c69383bf14ee29d47308ae9128203940e48289000208bc403831516b60c1c71b856d1c960d9c685865d1a7e35441b7879f1be61c0c09289411556159c75787950f1e32f427889e30c76376c3078b9b0e1a1c3c398873f0c4a38841ac8893113d04965b281750ae215dc5c8850d177d0396212842701b62a9457489411cc2276c53a8a770846312416288f3173a23ac6688339173e346468f8d2b11ae284c3a28aab12ae0cac1f9845f14d20b7c33d8611155a12e405c8c331a9227b422a8ec301563c342b380a5058e3abc20d842906e2205408f84a31c4226c42b683671a16039471b81250f421df4278864916ca0ad42bb8ab709e61f4c5cc81e31a65039619a83150cee08bc58d40db954a284c3a28aab12ae1094211832b07e6117c16380a513da29a416f8aad084e1eb44f580db0392045c53b8a750f1e039c0728681045e092c4038a8713462cdc33b85b50b9d036e21284230e8a0b1c05287ad084e0dc405c80e701b62e2c106879513b6164457446a99272105444f45b58b6a272a33dc0e3020a2efa092c3390dc22e7c68c86e50dd237941638d49022e355410687930f2a0e5c6858cbd024a0efc68986370a4e349c2a4865d1a7e35441b7879f1be61c0c27e870f0e621cfc312863b0d86278c6998c3303c603240b846259bca376c3078def1736281c7178b24823f16bc4d589ad025a19dc403811f0cf516d615787788b2325045098aab12ae1094211832b07e629a416f8aad097202ac20d8427085212d4251814101fe164444f87e9082a2a042bb8bb08b23115449f86250352078c11145279c96393419e8a290ac90b7e07080f7177d06562b882de814b0294552414195561f9c5a6413d8fc2200435440a58e420292062c6fb0e020a7a052c7230846109405284b506e1029655280a515461a8c3a28aab084a108c2c889570e4612345348b59152e1f6c4008140814b2a943a28aab084a108c0628591027a1c8c2118425155a0dc42518957091a02940af84271426231c2bb8a690e3a2efc2cd881d15120174296852714f62ebc3af81a9042a236a09ecd49084a108c391881508be1d145558427018a16445488e3712721c8c2468a691a3e1c4468588151c4223ac55589571d863c34509819502be1c742cd82c7027a2a2408c80b90bd106565df80f7020a230c3088565032a041407b80ff01721dfc2da4195989202e461984f3032a2a5c3e588070cf5236e33b89ca8cf708bc34044f3858a1b8c6f28aab0ace3abc6688339173e345c3728d2b05e635046aa8397077e23cc5bb8b9d1a2a196c32e8d3d0d86354431d836f1bb61e7c3078df51bde2e6c3818a070e1a38bc5d0870f1c8638ac3a38e3f074a395439f83d114823b2476d86dd0982236c279867b0c3e3b5c7638eb71cc213ea544c71d02be1c8c1638a8900021d7c33b8b1b8f961a02548c427084a2db457489410fd216a22c8c723091a12fc55641fd9a6607f469a40c5954a10943918423091a1d1455585910aee03145de89571546284c3518aa314d22d6458d8a90977b1c8c21184251779050629a8a7a818b109421185910aee050416387451556106c2138429142624b455289570e46123438e8a690b362efc06280b1178103160628a7a827b166c09e811b151220044444bc18a4e2a2616a8a89052d2efe3dd89ad0a661fec336829e964b390c5d08e591c562c925decaad097e12325ddc121023d164639187451556108c21289390fd220542c84bb994ce0cd25dbc66d0a65205640a8aac976b20fc28c860697670abc14f4bb194fa17a428f8170972b2e5414f4baf88aa11741ba4bad85ee1b1a5d5ce4b066639325d4c11b0bc12e9e4de89c315712e465c882968e8b1d145524b3791122cdc4464ba58a621f5a5d1c9c5053d0986128826085af1b4416b8b6f865e38825adc80713522d4412d4b418c3e1b7433d84c109e6236a59ac1370cdd1b4e7618ec70da52c9671f8aa71caa290427d8ec91d6e3b6c76386dd1dae130430f88db14ff19ec27948bb8af620345cb81708e8b29e4592462588ba2e641ba43ff96b62d021f1cb6f0e890f3e5ad8b3514fd0b5e7088b3516b622ec1e783ff05ae0f8c3128e648ccb2dbc332487d9c222dbc43e498396b62cd44c149f596de27d2363ce110d8d142659a8b5b0a111c36708870c89fb384427e438d966a0e321e6ce11166a2d6c45d83cc85ef2cd45ad82f689bb2cd45ad84dc89c32cd45ad84e08c7b2cd431e49e3966a2d6c4f144b3966a2d6c25943bd966a0ef2162cb35058915265ad85488dc72d6c371400b96b6002c6838d1c8d9b38445ad8b3511761b32260cb6f098113ce5b784f29743384470c4b9f96b634125cecb5b1a052e6e7088e1a86eb24fc55b8375069d031640080c4973308140d48176972f24e428f85e2902324e440843e18256129c1f04b958ff61f1c59b8888972727b408b4b918a9e2e3e33989a2971b252c2988882964b108c20d8427084a284c5924b8b93da23f224ccaad093212e424a4b25955a04ac2538b8306561e9c1f08957097e29a459289ad100e08bc1c08681068916ae5338957100a26b220fc5ab083e11ea5c4c5e3058e0d125c3c38306892ba61a38ae9069d219e3ac8866970b)))) (q (q (ReplayFast.packedGroup 6 0x3c344b4882714d212e47308ec31c6e2a84771886312d20df454486810689218e6f28df31c122e6c386839f15d21a04117824b100e0c1c18986871c961c3c39888f3055e04144618611079e34545768b411aa23b4c1b784111bb20a746f780511c0a2e847188e430e8e2a9c1f184fb1caa38fc7158e2106a62f3455b47cd904e233425c80ab094e2a840958a13178e280c37d83d507560eb424280a110c6191c4138a69094e04ac2d987ad032a0b545d28a7b052e0fcc3398ae313561d243a889c70b061cd402587cc90c70e0434084e9068a0d2c15e846d08ea0a4c148814b00aa008c5cc817302e205f41058a9101dd1cce34388f2898f259c3f588271272153c16a851315b2247c263886314ea29dc44a868711e615dc3b587330bd21df40b1874e979b085408480ec91e724e44794bcb8c8e259c3f58827032a153c16a8ba49793072c45c41958e3e06525e3cb5513dd2f1655588cc978727e44ab8b5513dd2ef649f8ed2976b0e0434084e8975f2a9c72a820497271a0452a492b8a923452234c3d3040b13ec1f141c78f622a7a072c5490cb903165528aa30d462a8450987ab064e22a45bd80c5070225f453c85351272209c323891514f62aac095806312d2259c52789d70a9e0cac3f58acf14d215fc5d740c594262a945bd8aa30f561a8c454832718660e745628b9d1542352429a897d14f2209c323891514f62aac09584a7018a25a44b38a4f0a9e2bc43f58acf14d20fcc2bf88d5125503165098aa30d46245455584a7154204ac75886591e1a0e0465e89f101761b845cf8d190dca347c69588d70dd235541cb83bf0f5619d435888a91cc23b0c771897101ca280c53483d50df62c7405083ab075a072c3408289073e13a415e80231ba2379423481710d0a11bc10281d7039a070c0e380c51a162e4a5d7c8d50c0d018e55186a3122a2aac25387ab115219d44b880e5140629a41eb8b1d0756018c0e586810512009c1a24b939a662e366898b4097172c6c69e8549137e16720e2ce4b1c9a0cf40e24b7b94f22ab2494c66d138e14ca0e2c92f125103165518ed11da601ac4e2840f038a031414e492b9272105414f87e312552dde7028ba11c552dbe3f48b1e91cf22a44734b6383fa001429d40c5855e03125a0ce371a56235c6aa83970dfe349c69e87071be63544704836f173637643868b259bde21f258dcd1515d92c46002861081cb03945514af786de34546a88aed9a3e29ac6938b7a952b35441b7408381061a224c3c3230092261a088c111156d2a4e54482889523027455b4a8984a608ba45dc7931175127625c849d09252a1e1058aec95032aac253812b08962a2c1eb48e791ce2a4a527c96912ae28a6555844b0df5272e060809901d5262639f8a4110e721cc4fa493f881e104414e491592ae1712479c4151769236e28c8854919b255c5aa8a130b89231e4b488118b8a2aaa3fccaad15162312272c3f50ff20a7c20a8b630fc61392376caa30f561bb20bdc7e9147a05ea3f3ced113723b4a1e4c0b907911f6629686b88ecb38b471f891516de39523a2c67315291c0604b8a828ccf16f414b8531025d191e4b2823a8c87085407745a58c8e199c321441f8b4a107a343c66d138e269215fca4f14962ae2067c2bf045d033606780cd0d0d162e14b85738b1615ca1b4caab05ef1fa44fc8a510b090b6617b83690d8e0b646e846fb97062aaa378c6c50d8d1b4e3ee8a248ce31f9c4c444258b362e32052c427084a0294163839e887719c421d467b827617822b8ca79154906367618eb90da63b1c0c645038a2e185c0ba44458fee1f62052c0a514f22a92214ca791549047657b8aaa814b029455085030239063676e8b40823f175414f411d955a029455084230836109c21484251426047c3918b0303922e4c4f38aa50f5e1a643d58aa313d6276c496818d14ea2a8434c8af1073e2ba453480b90d02250416f867b000208bc08e857116b506361eb812d0889047e49c8aad084a108c24684bf14d223145558957014a2a842138a130de2284c2128423118a2aac5568957091a12fc53480a5154227ec1b884b5102a109c2148577154a1a641cf8ae901961dac5b285110c4e18a40c685a9023e1f844d889b314f623f43d78a7515711bc65df85170de21a6455246f18d5e04ec0ba83810c89128e3f485a885d31c7c25141f1954226dc3298b1103e20ba22b8c29f0ada15dc5b2411d9542047428b856b025e1abc326813b052e15c42f6469181fa037a312caa10de2145c2cf460f938a13922dacb510cf5036e66780db1545164609885e68a1b184431d83cf0cba1b0a279c8051709128e2c68ace814b02942138425073d0fce106811681b718f406d43378fc21d920f1c57b1021049649c87e910a502965528a790149048619e829d0193392c19b8e4c814b2a940648aa3084a108c19583f30e8a2aac4ab80a514261a8c534867515aa22a4072c8d50c4608a4466874881b715244b783ce81931094211832b07e61d145558957014a0b1c20d84270852284c06d818314d22a5c33a8ad50cf6201c40087510e9208bc0b28bbf0a5a1a440b980c9154a10a420d81730042284c35186eb026e04ec0ba820d02ee04b4090864305120aac4f587f281b7117c6f288eb084a108c19583f31d863c3455687451556255c16384271426334419c86e1173e) (q (ReplayFast.packedGroup 6 0x1a4552890500c62a8410488cd155604ac25381e9106e0a9c5458381154a2d545098069023e045453c897d106e293c05780ad084a02e448288cd15562a8409580a10426129c41383df069612541ab80ab014e190c569805d031619e40974a4f954614d44bfc7ab10fd028604f80a10b0520de323880512fd1a567158e451cb21b2c5d74115823e0af44be891280c70e045098069154a047c527897d106e2cac3888a7514ee25f4402882714ce018c4eb81150d2a1fc433687a1152504564588115107e0d84594406394f22ab43238062952726944e0847a8d2b224444b83f5053e208c2bc87a10d2a292c23d4837942601a45528647100a1c6441b45838b062aaa527c2bd023e25f4489464381fa190c55b496b91722a4a24bc71f0b1a1eac24b46c78ce61b1a0f4c1cb010a07a2067c289019e1912482ca7915591cce1ae8860823f2a94034811f0b6e16e42a78bf50f0e1e1450980c714ce2e4433989050e91047e5098aa5154201a44668aab0c8e2014413893914ce0ba44bf80af0a262f040958b830e422ab4253877f0ed6047c4b48a4f12d61ccc1ef4b83919a2aac49c812b14ce20144138ba7119a2aac095896912c62ab42538a4f170625ac6054ba7978e26b44d18c0d1272299c4668aab100a209c5e389ad14f21df45018211155a06145d34c0d94f2280c0f9876b174e2ab208fcbc7135a268c50181f3023e0f52605c4c707bd2e9e14f84a70baa0f52517cba71da506162bb85870bd206143a746c78b1e28ba362c6c50d8e38b2604c4a706e1301e2b687bb0aee2d92124c249045d00fe13f803e980b19cc5dc483794ce2e44049c58d106d020e0608093010525fe533897e93c7052c0a482888c77278c31d4b3f84ea2cfa01fc14b007d300e3cc878f09e12ef65de8ed0937b26f4769497f85d22e421b1ca670f5625fa1a6c363069930062c6854e97ff34f41c445699da2142676989c31da6141431689bd0ad10dbe284836e97bb1c445ee485190b22dac42847138ce61c4c3a64bfd894e2fee5458370884b20142124bf9810a232e25388ca97ef282c49f48738e7e21ca5facb270da60a5a5f9ca8b0df52fc62a4865a8203040406f4469954e11a25f7c95715552fb6533880312ca2a5a4bfc67512fd065e0cc819701bd2eae10a822296fb2eac5be864897d705dc565868485b70b6c5ce4ac5958a2e721f8c3f115052fa63bc868497cf37645e24be586b20d324c6cced13192f8e62f810d18b92bce1c5841287bf2aac1ef8af307b11e963d28bda8ccf211c20a85a50ccd2e3645c8912931b2e745c642138892127c1b2821305851ede1d68a8b11721eda4c5c6751da23b4c4c5898d138a1d34425886697c31f8c448885897bf3174088c10f02212f763c98bdb96aa045a5ecc7bf0fe20a7a5ebca6914be2c725eac65916812486490868a8cdf04ec08d866e97a7219c56f888a964b37d459246c38d8618ea305ced11da61414208840f0c1520f64fc883c97a326d43fd89ac8f871f0c2d749cd8226038c08289cc979f103c1ef4b2987022ca25e6c3c51d912f2e163838109d12c865458b568d87039436147458e261d122c1c3db16420f521ffcc33197a160c2a4800507fd16462c885e2974332f45508aa319a223ac1dd4a079742281a5e2cdef018901a65528a79154a01a45568bc5152213645564bc5942625a41d18aab13f22f1c4134b0f8702104a576c2f30dea2d02199ce4b1c9a0ccc19d8ab6959f379432c8b2495232ab425f832a950f33440cb8cce930f1a041cf48bd9aaa0e5a431c3e707da04723e6c4cf06be2a1a370cced17391a4646c853a8b0730cc65e8aa10a920f3c45786108aff2aac1d186fa837b105c67240c59c0a2e82034c069155a29e4552406987022a8450980c5154a2d5453c88cd1556129c26c864700c625a424c8b150df6027c2248af1015629a40de8069030e062c5e580b90d2101a626c8aa5018a284c5aa8a79119a2aac253864700c625a424c8b1515421bec04f844915e202ac53481bd02560f64104857f01720d2c06980688aff284c0628aa514f213643238bcb00c511be5348ed30a0a263c2c187488817267459b41bd954628cc1c087ab0cea1d243ed80b901fa026c5874063919a2aac550812b104e08245e38a030df60eac0de82a7007a29ec0b8814b0702018a034c76700d206040be80ef01fa102c1f843bb8c6e15220dec3ad151602fc03f41a79056244a0cac1c903960a22022c047008a214a090ce4b1c9a048419d833303790316552857f12fa0eec062896912c60caa062c3bb154a03144be8bc5094e2a840958a13104e191c4668bc714061bec1ea83ab075a0e043408345032a29e424981cb0592052c02a80230d0a06ac0be81a7130e282c237457f94f22ab2237c07d053906562d98827178e280c55087ad032a0b545d28a7914f6124c1f981cb0592052c45e42b986fa0eac1d68681068a0ae445c841381320c6a1ddcaa5018a25f45e284a7154204ac6198a13015612e453488cd1d62209c32387cd12d2258c4b38a4f12d60f5c1ec87a7162a1fac6a4809f08920e0437082bd08da11bc1dd84c7159e104c2bf88070e65104e567809b0afe0c84479808b0562104c34346e197960e046248cbd13e202ec3708b9f073a2b145ce8d190dca347c69588d70dd2374437a86591aaa0e5c37f870712c6) (ReplayFast.packedGroup 6 0x31241628d490c8226325eacaa514f22ab25cdcaa1025608240b88b7b81a62ca25b6c5190bc92cb621288e9916622dc53388051721006e00d88e8959f2db459648e9803200744744a1f9c121c321e6cb490cc618ea16bc3cd05ad1d7e6e88b75132a2a3c0368e4309f61ca43a38eb70e622a9c520866488a72ab41d184bf08a516ee31d84dd0cc62d22235c7e90df511a66e886591bb238243868ace87db38dc6e883ed16ea2e6c39343ed9ba22dd44ca8a8f00da390c3a38468821b043455284d916f50436623810d0e462a8c1f68a1f0cea2a840528aa50f561c843518b7b064e11ac5518a1f188e04340af80a5154a1c7435189570b7511ae5558b1d0256129c53480ab01420dc454e875f08d60eac53d8475054e0a4c54580c1154619d453489a307020d14274829110f522fe6f28d1f1ba22f5215cc7e910a5043655183ed143e2a943d586a309362ab426c8c5b1556311c1f68aa5014a2a8c3d58675021a0aac0ad815d0e922a8c50f8bd714d22a8c3d586a309360ae44b4832a85732a8c35187ab09362ab45508971140619e4106832b025607241d58a8b117e261a086caa515461a8c1f68a1f0702316c3d5849b155a2a8408684e918c1043655183ed154a1eac3518a1f18b62aac052849b155a043415c896914be23143d381cb18a504366e88aa30d463ac45558ee30f56126c7868aad0cea1ac44558e611d8632f44f88ccf19b2347c05d800b154237945198837104e1964624854f178e0b146268bb9140618dc5eb8e3712ba346469586e511ae1bd43848d49117a1bfc6f98e090e1a1bec09581c903960eac5458987004e008c0b881730412075c0e18c3307fe342c348860b0cba0432630c0c301822a0215ccaa30d46287c3d5849b155a31345338a6906560ae262dcaa5014a233224dc963093531365518675115208a63a482290ea1297e1408a88932b379432c86f08937297c551867509362654454822982ca08a21f6cc4d09b20fb262cc9bf037931461c18c5109d12df61b08ae887db2df41f68c4c98af1fa449c89f913de214c28985a087cb2aac1d184a707ca0caa1f6c4bf07da0caa62ac7eb0f9d314e45c898698a31e4c47e481192d22042627c35706f20d2a5becc471472313219dce4d06762df2626c69f1559312e49c85130989231e58e88c7091920461d18810988f311c5c58aac91e7209c4794c4794f22a92348cd0b1a3e257442786908b772c9c2dd43e587ca0f7a48dc281123531162028b0492ab08244aa4c43870202e458c4229935608a4108829e988331245924c3f8a76000c0fe4c3d812e03ca61dc09b1505293639f8e2b13ea39145264bdb97b62a92607c415181d19be28c866f0bc12e663d5871117312efe1018b488c8f224c323417b94be05ec5df4bdf97be317a61cc8051296272261bc66307112e2e0528b8a986b14d456c4c31851a2e4c3b84a05882a1f1c295841887a339541e849b1940a26c42754c2f80da0f4245dc1d903ae22ea616c53b168130ae47b861098531e3c2f34c278f3e37ca607c52d11112e663348759181d22765cc8aa28d3b1a7444e4b45968a1d4a612c2f1183d308e0c881690e961d4c5348723092530866018c06964b347c6858ccf197a30cc1ce863718422a8a530cc5f0abe3172487c577121e238a086ccbd13e202ec6678cd9073a18dc4ae8d191a16344c6968a61072e2a8c54a810d0f3e376c5924c1f94d2307c5604c2187fe19740864c1f900e1d2404d8320983b0a5c3e0864f0b0928f625a8a3d06e12e6634e82970a6a1eac19340b5816a2e6260dc7e11449306638888670e75305e178831e982b0cac534867515d50e6e33a822886f70e6c1bd49cd8cea2e1a2dac5b51399304e33589a498232a9438887ab022d303e3a98b45103d29ae6ec86f994d62a5237bc6f70df22ae2606c9390a2628b2591c8151646137a5fac9a106612d6e5918370821b2d2447b89bf16b6317c62e8611021a00140fe4bdd92be0cda5edc2c518921e4c4044bc1858a18da5d7cdf3174f38245274ba586b22ba25c5c06307da13640318aa514f22a42348cb1b171634f42a480050d212e7e25f848c973b37445ba4b9b951e390a55fc6cb157d2e6604c80f2970f299c4028aea9707391472c41bf99c606fc6724b758c7e031432c463b9a16347c31d42e98b6e0ba2101cd331a6a080c5ba4b5b997a2a845a4863b118606f60de8ce296172c2c76b4b2186fa0d12549c29f07ea16b2374c5b9015a2f022d2c9670e2e16922d8c8290b622e921dfc6e9077d0bce17983be8deb1ba437a44c185e61bd21cdc4c107351c365cd870c951f2e6c7184a4f973638ba19cc339173d02ee05d8b9e872f355c1cb495d99de2e72482c3df151d22b65908aac90c70b1c5c3425984b22d6a41bc6ad149d127624e8aac8f9f2f7455247cd8e362a9209ec95b027905ee0bd8aa8866f22cc19b476597322a8227cc43f140610e427c84c48afb02b42be474581ee22b21dac01107690a4641582908427133c10946bb92ba1d1234ac8631d85113622687cc8cf32f6c55241e383c62aa2100c131040115162a28aaa8c8f24cc35d407f816a01fa292c8290f9d047e38e895d0ce61492036c76505c9014e029806c80c7018c55285b9023d062e39287310d29047e5098069154a018c53388050c8e16dc5c841158a9e2fd2031c11f1426))) (q (q (ReplayFast.packedGroup 6 0x29e455641859a7a0e5a0a1c1df08fd04365f98aaa819f24e45bc40ab8cf21cbc3de40a79406112c5f78bc68143201c04fc9ad16a226a2031c06309b22f52031c063104d01a653386c680c701a405280a114062f545098aa5021a2a845e38969013e118c0318a6712c625944ab8967116e0b5455583ef08960a9c05380a1142602945018aa5178e043404f846312ae2aac034806312ce0fbc1538bd512c625a425387a706e2072c45c80ce814f1fac49c851315b220fc429822b094e1e9c09488c906e20f7c2f1872303961df445c8289030a095c343829e813f284c05280a114062a945e3809f12ae2aaa04fca13154a01a40a188b7014a22cc16a88b517aa02845018bc712d2027c0868aa108961124253894f06e21c8c0c788b514262f1c4b4832b094e22dc45982d5014e315c1f240a7815622dc4b48a1311d2255c4b3842507be029c05c80fd06320c44541418f98ae0f94605415b8dfe2eba0a1cb8b17a901a6413814317aa029403480a11406284c5528a39178e25a44ab8aab14be23143d381cb1172261a0a1c82717aa029403480a11406284c5528a39178e25a40a184bf0655050e0528069142602845018aa5178e08844b48bd514723c346f2809f1dc62a8408688eb1a3e32f44f880bb00163b0c4ab896715563ac422584490932374432c8e610286284c5e382211cc237444b48a3912ae2aac24c8eb11d863c347718aa111d6347c65e89f10176002c104832b118a2c540558a691a92063c55082091cc219646e889571d62379468f815b0172313c07e820315a62adc10a822303a607e468587bd0e9a1eb44c78ed31319063e16a854f0172313c07e820315a62adc3738215044613040fb81d303f2342c3118d1719a233643708d13117e2ef402885b101bd050e61987eb12720e7432086e11a3234ac37288d70dea0cac2538b15015629a46a483df098e02b40ad814317be063c3d6850f1032267459b846f1a1622446898c2c831f379432c8dd1197a27c405d800b154223ac1ce86410dc234643728d1f1a56235c37a87091a9222f437f8df31c121c344ab8eb11d8631241e78b1b031e2a546858dd907ce198c1f6898b1692334426e41839be60f9a0afcbfd151607244b540a1814202944ab8a1302be2a920bec0e10caa30620afc9f9104e2f1a0aec9570b6904c64a08ae88143209c5508bd501421bec55583ad07560af44c3411d86fa08643d689cb18a502867308a13154a2f540528c5b14723c345558667021a2a8444380a1154204344758cbd0cce30cc1ce86410dc2347c4f880bb1a3234ac46b800b0dca221c6e886f5127239845098aa517aa029462d8a391e1a3ac45558ee30cc61efc08e857f0df604ac47489690b062f1c4fe8d4902622a844758cbd18660e7432086e114261efc4748aab1a920e042878c49075a0eac3408969178e27cc4fe857b0f261c4449c8a391e1a3ac4771815d14ee1e14557815f152a2c6c5d083cf032e317c308855f124e1f8c44887fb0c1d057e32c8de518660e7432086e11a3e27c405d8d191a56235c00586e51ba21bd438488bd0dfe37cc704870d189238dc3318dd907ce1d7c7698b49138a18445e984dd0f7a3344543809b033203aa098c367145a1f3c09887ab0f5e2e8468a8509117d0286685857f0df61a540958969075a0eac050858303061c8c0af871d0efe2c740558a6908da175423a829302fa35245968a13178e27cc4fe8aa111d632f4619839d0c821b846898d1f13e202ec68c8d2b11ae002c3728dd10dea24e432c8eb11dc614343e484690c2d05f65508a130d020e044c38291054e052c011805514f605cc10d81ab02fa2fdc4d641839272284c51c8f0d1866060c45988e914ce201460285b90a26175434386e9053e1dac3be81848307284c5e389f313fa2a84555812b0cb237944758cbd073a19043708d1f13e202ec68c8d2b11ae002c3728dd10dea1c247588ee31c6e14340c18ba1163619741cb86ff1be63824386818f071223dc4618a05129a251c32f43899ba20e246ec875f1a922d2230bc53b0a0a22fa234c5190c2e17920c7c70d1bca374455088eb197a0e7432086e11a3e27c405d8d191a56235c1cb86ff1be63ac45558c491a922a5423483e711ee230c4df8ada8307063c0c187ab0d460fcc0bb450d9a3e2a844758cbd073a19043708de513e202ec68c8d2b11ae002c3728dd10dea1c247588aab1dc60b1c2d98c491a9222f437f8df31c121c342348d331a6a23dc46189bf0ede2b6c1f38a9516362e841e7819718be29dc2af44699c6e347c6898d27197a27c405d8d191a56235c00586e51ba21bd45508d3d117e2a547698dd9138e2714286875e87cf38dc234411d95563b0c1f383a30239221e5ea8aa1155628a41d683ab17691efe2dc8c0c8e7b16cc3e74667954a02944668bd5021a2aac55086fb00fe2a2c0a58b9a8c0b026c3de450f8a1e17f4630450f8e221eb43df8a7714ea2d5433389470c0618142768415166e2e54287899d178e27cc631466796aa29d453b87110f5a1efc623815b0bfe119c443873d0436199c5e3499d8a9e266c4ce82cc955f25a438885a50cda1fc44e38bd71352072c10d8aaf1515318e44587bc98c31eb438887bf188e28142fc85a508ce086c2de4c5b97162f52623c4ed1409263665e89f10176002c68b86e51a56350437a8aa111d6) (ReplayFast.packedGroup 6 0x2bae2898aba846708cc5804ae78d462a8c0fc86991541098e14b82630d41049e55584a5127e2b9c23b812705392b9e555823f179d2b6e5458289151308dc54444f7897e13da56cc195076e0caa0b2c75102ca1d2223ccaa10a3a11e2558c9c718251b4e2bc85ac80d72594369402f80d600ba557c4250a9e29f2543caad09aa1252542c705176606c253eca130b3627ba51aca1317a128be1c08be494530a343804a17904610524fec05101bd27d616383450701273629f855c937b0de41a98b1893630a14590489980e207e455047299c56391439487310e7e22644fa49a984ea0fda4cec4fb131b0cbc72a498b90662f7242ccaad16b6124a154c51f055221624c2c62d0c0121763f1885c93071eac2a3446b848611aa045c08101160f524b5caad075e135c548482f905e216a110c4b904411fce0a6892c81b70e7406d474b93060f3c55046c798122ab20c8c19102d21d2a30bc51d0f2a17b2297c2970a5e1fca19cc33919c602ec4f88cbd19762bfc672436f8c2e0dba18cc319154112ce25986c68b8305542e0476f89661dba4aaca79154920864108aa081430284556492798aa2a9248dcbfd1559245e0708c0e82fb044c0be46e981621ba20b3c0c702cd109605684248e7b02b439e48b7874e25a450a84fe8b5f09ac2d741b3839606ca2bfc7950afd20461d788108d431a8461a41f984ee07e2053c43f014d024e45b809289bf137c556490f96462ab2486c9b11555240e5cf8aac8da722cc3694583968a1d42145c2190b05015e145805687670ecc48d42e9916e0ba22b9c8b70ae50e1e4a0838685c30b8472541f783ee2b1247ac4d704fa2e9200cc01d003206c230cc619185113462f3820d17610c0e1ee84d102ed01de03b802706051e063c08aa090af1c8c25a8a3506e11f165558959147e1f122faca690be9211e3ca859087770ac42ad40db81b60eea421caad032a2052175caab09622aac11c82ea89cf0e9c40943419542280428e84e682cf2a841a08a0102cd192e1ad835315a514e6423841510861daa170ce4d067a0b82268c02d1219059e325898480ab2a8c0a682890b8201540b38538858713441614831882a209c46d8830849b08c4126482f9662215a39ec82f05aa2b62212ca130849089e11c83d88447089c11e885a83471cf45524103842a040c1114029834600a40cd416f95420824095850f15f605ba1f2c3e5033b2bec0ce48e992d20e9c509897091af1e4c2f285e70a3215d43dd48c995620a2245ac18f1549229644587110f79226676d8ec914822a9c443c32f1cb11a963528aa48777333c5518aa1197619fc1dd47d38b7630ac5a447cb94362baa3b7c6c715290b4e555823705a51d8e403879a8b33395c27d413395461de414e813314391436555843905f30be455540f981f230f218fc77914390bae555812b0b31089e1138245134d0a0e28688a305d5013e1db82828073013c01c831e8ebf344c69688d6803f007c00c8097085e0c7a3a6ca1b13991cbe41583448e030b1c1a2425d940628040bb404984ba012236acb6f15551b1e1ce86df19b21b8458d46af9db618e42ce469595421a344814693955a129c1d183708d1324e4487433b8676392a0c1cde50f3e060a333c3810ee20d0c329c0991505194644b8ab28c2f138461b460f81f21c02300ca2f1da1131e5f58aa0810b021426345c185121dc457e45b59272155a2d7c7630ec1167e6e889948a1315dc284459d8dba29fc0c7837a8aa32a840e185510d0906ce04386888363338c672859d154219fc55181b30361162e550812b041605ba2c1c09b0c0203aa2bfcaa1041a04ac0b84401904e284c200451795a61a12287c95515411006402894b11050ff620083fd00a2085408480ee82db0a14171416b82d605b435b436f873a1b7c66c86e10c6e152458d8d0b1a3e0dba1c4c3891555143644588a505d5142649c851d0bc1131e0958a1688ff14742cf447592822ba208ac3ef02290636764818c88db194460c41e7904e079a1f2c21907c90ec655589fb12ae0ec21f6c4fd0e1d0d1e10b8008817f02fc1a343b19556194c4db85ae853723fc375415f92b6306a038c07114f22ab2050c195181101c653c838300b60a140c7807108be245c5908ae9058e030406187950b2e297c1d8815513d629d44f389df14ee10cc0af894107ce0a8414d80a1059d057e0af8aaa87cf24e454243b1831e1e541428383068a0304163869900e2246c0cc815513ce276c15681350b82045c391871f0f4e1f2c1b883b1155612d409685850a421f84573438994a20e221ccc6730d250e265558a0907310a4e49c851d098901c60388a79155906c60d8829c82af0fbc2c54071850a0a4c25383a714f2117c0388b09046e135c1b8843302ae0652038c29314f224e426b851d094e0e9c12183710392261c038838882ab055c0aa406780ce01ac50e43e58cee1b540cd438988be065c2628b6b10b10a4e26b828505260ee403a81988633145c0ba813b0d5d0a863e9856d0aee29f2149c28515560a4c4fd824312721474262429380b6117c574838305420a641a282cf0866030c060807102a90a463a58b590e99095e3918116844312f455b4179897a05e210dca51183907e621f836c83ef190437088f512b9077e4de8ed083330e0c5c0415582aa0a220cbc05b07062264167418f89b2)) (q (ReplayFast.packedGroup 6 0x25944b38926818f19d41148a69065502060078c49058a2b1457b8ba1154a0094391838101721eac33a8b2901a22a0c04d84610e9229a41954057904e20140358b36803b0ba408a400f804a2a84391800f15460b6c57b8aa5019e2e842d987ad073a30cc00e814b029a053c0ca8d49022e063c53a8a77002a068c54a85df0bba04fc68589a1105601cc6898d1f119a349c37d8d3d123e073469a401d801e0b6c57b8ba1073a30cc55287ad0b66033c551802515421c8c0e58d491a3e2a540d18d0b1a26349c69e88f71186015c00e8005037603fc29580c70cf2177c2ee8081105626843288243082a233448f86fa8103289c09f819509060974040413f81720e7a063c0b909ae1dc41cf4057954208240fe804100ad003e007800d002a0652007c0c7001e005c0ca40c789b202fc0128aa506d62a9439183c710121e3c3cc8b03040e031c05785a307021ee433a8a1515e229dc4b38a690d3a0e6c1148c1f13561d240b2875103f611f429482670c061bac12f813f1572281445c898715d2297c4a082ed0d16158c55442078e462a943dc8b030cea28545788a690e9205943a885ff0c061bac10383cb1172261c00086a7052d0f2e50a8a04878f1a8c552436b8cea15041668a6906550c8e50d8a3284970e44074408184962c04040831c852b0e7431b425d8b1e252c309417d8f2615ec528817c839f034406f41cd912a224c2d785550ec1033e0078017032901963ac85f300c902de47b88c3016d02fe552802515c2063c54840b7882a019646d890a804b019424481cf004a2a8c16d8af7154a2e841ce8c33017e00340328aa1058a0e746198a270ee220ac01e8c490b66052c4b480b714262f1c501850e816f122405b8381133e2aa43918aab13f21fa40678b94817f004400680be80fb2aac3f289b50d05009655281cf002200342448065104e00943b88681073d00964b486a3142a27bc5018025039e2854008848900ca19d44c386a30f622a8401380230a6e2dac0b98053835e1baa012c1cf002200942428481091201944b48cbd154231241628ac50c822a9414a8aab074e1a8c50a8053052a2aac62482c5158a2a9457b81cf09121c8c03e86750d461eac29e8c49058a32f45508ce319ca23ac667863707fe02dc0e6875b016e2ca41c080d10c0a03ca0e6c417070203e203ec549189232f433a83a70d4628541d189691542209c4f78a7514ee280c4f9807d154231241628cbd0c6e333c01e816e80fb30cc1e78c5f18ba157c315863114b226ac1cd832280a7342c0958d131a92347c6938a950d2234f431b8d33137e333c0e6814b104e27bc501825d0f0200b41ea8779004606ec029807d033220e418e432393820a7a14acaa5039e12240328295085a00444c34295904e1a8c41e41cf890a122c24481cb15b22a2c5558aa5119906ee6858d131a92347c6938a9516c634f203ac56d11ad00964138075032a00940dd800d004a0e8c5558075048612240328723039e003401283af07462aac1c080750486122403289690e462a9405f87ff069627e41b58bc710a628645d082c5189216cc2ee8b94839f2bdc56282db058a312455286a3101202fc2ee85df088d06ee619839d158a2bdc5d08aa50d46286440840e98ee2191202bcaa11a6626fc0e7877a804b01d40ca802515462a8416d8af717422a941628c49073a16cc619814b007a289c6a48d1f152a1eb414a402580ae2bdc33a838100ea1214244806512d232f45508aa51a921eac54a8195001a0f1c62482c50d020d140138023004a1dc44668bb901d21a8c555807907961a141918ccf062e18dc2a881bb07fe03e414e432382fe298a03cc07901020c8a1e3caa500ea1224032898714360f1c03a8195004603a468f81e91a16344c6938d3d1a66073c0e68780878f1a8c51941e983b2075c3c040e9878e10744668aaa80af01d4244806512d21c8c56282c5073a31246198a5300ae17f45528a1b09c6072c3f78077119a2f1c5ca8aab14062dec2bf4057954a01d40328ac5073a30cc5298381090212244b4872303d22b141ce82c5189201d40328c3314a60e042428aa1173e015c4e48c39100e0c6c0748944973f01d40ca41e98d4628545e383450696280c06a80d313f22aac1e5817100ee2f6c0f44b9b99b21b824a2caa1001a01940a9877112890a56550820904861c8c0d186791a1617742ef8d131a4e34f469981cf02e2280c14a8852817f26841b080be96e3352445e46838d062aaa57bcd4915ed0f0e768856707862aaa510c537129a288423349a7934e2dc44d24abd8a3a2af25cacaa50f5a19e25c5cd2b1a8111fe500847e97032f8c5b14b799bca19645e24b6f891a19d45348957142a26aa14dc68d05352dae50c8a9e965b0a145964a858e162a125adc3b1053d17b62bd85ec96b3090c03149af942a26ba5a8c06315512d2e3dd809e89ef13dc5564a05904e281258dc793163514862908aa0968b29e4556488d825222323aac29f10ce161c3aa42498cda26dc4ab89a6846308c41244b3794ce2cc61748b90965b20ac5e14b2388ca0022341c4eb16961a0a367c6570d9d1aee35586ba889f24e42274a9f953e2a8a014c02905392c6e2ba8b649633208414f492d886e24b22d8c6ad0b612c2611c8a5e95ff0df44fb4717886e029421945218a3a148221dc71712ce10ea57ec37d069d) (ReplayFast.packedGroup 6 0xcfe5548ad30c960bf619f82fc86d70e741b58cbc8c83333c32046c5974e17f435bcb731bdd1ace0b78aaa866f290c5cb83368d5f1bc42ebcdd10bae2e9c5ba818a8d4f24ac4b7852e8d4304b432b8aab094a1f5234ecaa114121482348c0fb13f915fe3ca8aa1087215fa345c87510d2216a015c779053a00ac0b94689934a2ac45d1467f92d20e8c602439d873a1b844ae8add052906760ce8aa28cfb1b1471f4671853e1eec338466997e2196c2e6465d8dc225ec162457981ca25ec2d144798f2a151a0b4c57902d224e41e744138cfa23fa0aac4d702aa03041a243f98f3a11e209ac13507f2104c144465b9a3e0392321c7ab0e910d5e1ab86428ca306542be42c5858a1b844ae8add178119062a68cd912ba0dac65e8bc083c7078c554416b8a5e24ac65e867f02d632ea0f1c7e914a22b3c0f146378a9a180e0dc8c4885c31b8c17045598b6a171437285490ab101963ad80648bff240c5b7438d8a9a0e322fece0b149d17ee7058a8e8bf3382c38645e99c122a3a05fc79f017d177e3cf8df48bbb1bfc05f45d78dfe37d21cbcd3f072d173669f8a9486730ce468b45cb86723462005c339001502ee05d8d168b8b02ec68c45b58176002a2d7c74b0cb5168e3a5865c8a5f1d2c68a439d873a1902215c39d0dbd0b161628640841f10ac10743a1874224b226ec71f0e3a227213cc27915b512ce5bf8aa489472b64556436f89660dba1c7c9650a5d00261c78008886f10dc26e43cf89462aa212fc25f15450f2e1e78aa282a305441e5427384e62a222becb171559109606c891684df030452a40af815e1ba2008c01104dd01ae416806a82cf02bc21240b181621cf2059c0b302cd057e459815e8ac720a435040938e2a024a2afc2430e2d0b8637282e08ab322f417942e185c20bca2aaca190b8914c641a85308a9b0b1436f45318a6215f22a4cd1f0cc62e2a270caa503731eb40d141b78672342c0058d170dc9048609081b703720cca181c0890605025e10687808073025c01c80ec879b13841e645419542091c1a08abd053d14f61ef8af9120914be4198a248a5704645d443e59546086433b83e4872709d45f2426b8f4609aa042c21707262c8a006c015001a0654042428394220a0a294c4bd15a5143e2fd85f91105002610b84bd09aa002227cc4cf06b60d2a275caab050e22e454582f889c725041a544dd940610e457c84c4899b0e044cf44af932a2afa113c22715550c8e1918aa289472944251449b8b5225041a7448b9c6e0b92244ce2315521b2c4c6433792da2a8211dcaab147e25643e2829f16be1d1210fc95b066e087c11d4483911a220a240c51904021782123c51d0ed505ae4758aa282c32c9c42641258cee04d45dc4047954a10b4147828d09b629e45568195147a09f43f489db13d620bc146828f14f22ab40ca84db085a210c53a8a7704fa1fa4210843113ce276c44b8893118a161427581ff0f7613c40e687a1024a21140b084f10f761fa43bf87871842011c17386b30fa205ac2d441618f7a091c0b085a8824b276c4f5812488fb0fbc344441f94ee29d420f418d87a60f1439f818c88cb2ab426b849488c319d43e54453969200643858b62888f2ab4253845284df2aac00a826e84e32aac0e5819504df08dc540426d92ae1732135c27104de09b413586ef0f1a1ada20ecaa9010e156220cc4150832286c29687c6882f3abc75b818f0cc90b0e257820b06b60b0a1ffc27d09ae10ca1eac01500262e4a1e7c05b09990f2e1dc8bba878f24f42f44177954205dc501843912e103c61c080f08737392c4928e4c863724e455e419d833a066a12ec3b9076e1a02107c3b9085a261a0fbcec90d5d02060408cbd0f2a2a92040c0810f262a92040c1f715c20f1c16d8aa5079602040fb8aa5073a30cc1b0818f165102061ce8c330bbe177455685d70b96020435185370f620e041078603129a209c50c86a30f322a842ee85df10fe233433a8aab0efe063c375812b0f7a2ca40d781cd123e2b5a107c25d0d4e209c50c85370c2629bc48e839b0136162420a88070cd20c6c3758a69097e083c2a789aa810314dc3d88aad073a30cc26b838100fe209c50d83cf073a30cc03f8aa101022cac5bd8151155213e43bb43cf8c26220c2c488010a5e0ab407443cb954a063c0fb8383073a30cc5708aad079607dc1c1839d18660a1c32243cb879606541408644879707dc1ce8c3315c22ab41e38aa1041a0f3c0fb839d1866177c2ee838301722cac274834507962aa21e7caab17f2246a1e5c82b15750f1e3ca8aa484bb14dc3dc825c87770e041a2439b8f721fb218ec321063a026c534874886d72a8c667867f17350b863af88bc855327e43ef854c838f071c55142679282218212fc14d1475092e12182a881b7036c32e42079a3e13720fdca69095106ee28e879507ce16d4593417988ca05e209fc78f0f322ae208bcaab0fca2d3207fcaab12721fa43e4846903fe0a7a063c3bb05c102fe381870716e637ca040c4d7049500966a08d1f1a55003e0078c49058a2b1457b8ba1017e009465e80c7001e31241628ac515ee2e8455280bf004a32f4550872314361a8c26c808118660f3c62f8c5d17c618c40dd87930f5619d458182570b7216dc2a7822914d22bc2063cccf0c6e152400c88d903762a9435187ab142a1364391849b018e))))) (q (q (q (ReplayFast.packedGroup 6 0x17410c803315522aac53c8aad094a0e044e580610a921bd468f88eb12a6284c32c8ec31e1a3ac45958c33065e388c730810f0f061a646a48cbd117a2f042ee892b09fa1be46ec842f02023b8c06f811912d213bc54e8059023a126402f818b01d9043e02e821900662aa45558a79155a129436d8c490702272c668854d19b2197401780611a3e23ac4a98a130cb23b0c7868eb11ba2002c2e586e5165630cc1978e231cc21e146a484c106523b8c08d8cbd178224ac5b488bd0bba13f437c8dd9085e037c4b484ef153a1264076810f0231062e15e819a8203254c5568381139627a408041199d86388c6f28def018a1ca40c58ed11da6167c4e389c5061103b625e83811656398436d82190f260174574839f13ee192c3e281a500be1a0452d879b062a0c4c0c180ed09ee141206fc8eb18921b6c668854d19b219745e0892b00ba08645548aad0df2388c2e58b69117a37446ec842f00161b9426085dd09fa347c32c89531d863c341c08b2b1866272c1978e6102320eac1d686811586037c505833709ee299c3cb81828233388c6e886db19a2002c2a68cd90cba172c37284c111d62f044958b69117a177427e8aa912a62ab42528f0d07022cac619832f1cc2086402e849906e2125453484bd02320cdc43d82bd07ca2b0219bcec31c4637946f780c50e52062c768859f12521754184c6110b75046e7718dd119a2002c2e586e51a9213043c28a7514ee2aa44a98a130cb2209c7618aad094a3c341c08b2b1c46398410c879300ba147450088e912e20dc424a8a690a921e845b885dd09fa0c2419b80c306860f6428e87931da23b4c08d87d487b31e1c0878de4866f0a2c1a580f51282152a184c51d14ea29dc32c8dd115520e045958e610f260e7c4fb80c30f8a1d2c184886b1bca1e1a087c2bd021e22e208dc41102350ca64a98aad0702272c4f381018a0e13d41d3810114d212f425c811995d20e7c32581a50cee017c4d187630d0101864138aa912a62ab42528f0d19a2172c1c08b2b1866398410c879315420d0428e8699140223a41b884951a3e15245b887850a9635244a089f70696030c08c89cf00c222e4194411995421a6466881011dc60ca415e87b911710406213891080b30eac584402f80662aa45d2827d119a017410c8381139600cc5548ba5134209fc36d8aa9155609041c089cb06b215c455688ad094a2a2c030805f00b20f64578802f034900ce3d682190f26017449c8785023200cc4ab8a510fd21ebc065876f043204045508337029a233219bca7901960e044e5857b0f26175c06187f903ae0cdc46645d78702032c08084e9104e175c5e18a128edf2c7c53a8c068067044436d805d0f0a24e408c8032822329e4556410f80be0672019ca791e1a08641c0857b0f26032c5b28b970f7e30cc3d786631d622aac6688c49020232f45e0854d19b2197455088eb1256002c2e586e51396398408784a71a9237442208d1f1d8629d42b481110186052c0198287051e37947718a130cb2015c5764111989215342538cd90cba15642e58cbd17822a84475892b16d222f42ee86f91bb2177c37484411d86347c0958f0d15161fe424c832b03ae12f43c08439088611247718bdf022216ec076863f05a221f432c4441897e0e8c24a41d9832a1fe2087caad15560e044e584e901862a2c24c80a10656129c3fc827b046e176425e831303b22ba41eb80ed06aa043c22046c590822f1a2f6c2c70d7910be2ef86c48237000c08d842f0f49040628e8939101a17b405c81008baf24e41c080df14161f42065c0cb16510ca671186591bca37445998ba70016172c37284c10e1213f47618aa9065e14743c98cbb060a3ac41948ed11da6103c4e289c7150a18443b785bb1bb2167c2eb47d59da23b4c0ef8309138621b23e8caa1029a1e4c2bd8367172e05f43158607053e280c002877902e51f2e26b839e8f8f0b1c3f584e3101d1ee602f819a8f4b24c42f547299552388c39447879c462ccc34ecba7065107d60fa854a86532aa41978725094a1cc44398a41154e39640ca8e43047238dc18587868613180428285750c52185a182c69d1541013637c8be6805f2aa412084a50f4a01341948305061200bc076469d8cae1a7208cc11b023217b227bc62b1635073e55684f716061ee2065c0cb039d1f1608d8b6c85f30eb417c47b9955a12fc1d784948d0715b434147a59552090425283008477038407b811304751e7e5708f0c8d4f1ebc3d082be8ca31944556462f999e2a8c320863d0d4d07de3a08ec303ed18b631685050c5e18022fecba7130217f23cccd0b0cd11e3e25d84b7156d1e363308e371c7d1e1e1808a3105f602444a087930bc51dfe08381b08ef71524685875e8ca70df40cc86810ca622e218dcaa106362c623bbca79155a12fc57845ed8f2617b23b0caad068a1e9c5e486c68e9727944eb88548e7b09144d3426397da13cc4b3849704c51c765568195121d151e16385468e2b0a5c16a8ae28e1b135c4d847078c5615d42f043f187020fc217fc2ff12822a6234ac69515411bb634686ec8d2b1e4434a454b848e152a306c0990c191c0e0e6874e8dff10e437d46a58b46039408381bc82b305643528aa288f311e455240439542053421f804287ff10fc1ff46f19c6e01b2024c4bf00911ba650f86b70bf11b7e2d9878f0f49) (q (ReplayFast.packedGroup 6 0xbc570808f006101965568a5d091d00c655588cd14a21fa43e08745127227e4413819f00021af41cf883100ca1c4401881690f7902762db85b915561f0452887e9058e24e453a89f9163e067c416870d0bda2f0c0c387111322264c3a8408f81ba2b84163808f0f960e04514828f0ca1023e06e85b3189215340018119197a0b142e285490b6e16e42a78a750e2239843cf82c7127215ec017879300ba3b8c5098827119a015c5e38eb1140635242f68381073e156445e8dd10696177404780dd0b6631240018119197a0b142a688270b6e16e42a78a131a92156402b85ed1ba217142a488bd0bba0e04163834b178e280c4668eb11dc61c44730879f12723b0c017805d0fba04a404e8a1301ba16dc2dc854f000617b449c88270fba000408c82c7073e2f1c5018aa115c221ac14388510a3e0284095819503ca2a2a04ec205013a034c0b7409d9bca16cc6248cbd058a15342ac83810bda171455085b70b72153c38886631a3e39843cf82c70af63b0c3c98c33034204143ad86110f7a14bc04d8163117e03ac07985e10c16085c10a809d0a3e06ac2c581c0811f1fac38a82ad0ce604b453b8283011e14ac06a80d30f01023e1c08aa11d8608a45348bd7001e060c282860b0ad21d6c0d587bd15ae026c2f080eb011e147c10b82150f0202a40e0428390f60aec45c8ac115e5081607b87f10a0a2f5c007818283cb1e040f2826e834337442a682c50b8a3b0c282829f0b261fdc5a0809f0a5e091462f85c310a1061e5e3828310b504662db85b90a3a2804546882d1796113a06ec02f0e221e4c33c408584fa2e92001c00314f22ab2001c18f060a2aa41c08ae113ea000c4668a29006101be5548ae113ea23341c08a2900630a3c2168842802f1c443c9851d07320a5c2ae89cd0e0e30ec3de400395562aa41828ae1002e141c25e8a69074e1264163838106960d4c26684e313ea2f2c38884f9104e16dc2dc802f1426153c2188421084e0d1c5698031066a08a4299801f0006049a018c05d0cee1b640d0401795522aac2528eb1060a0b1c2d9838106960d4c2668c331796374427189f51a3e31242a685b50cc61b9c38884f9104e3984570879f0b6e16e432c832f1c4600bc3c98ee31426153c1a38bc711d6280c5008d49197a130416285c50a9222f42ee84fd002e32f44758aa9155612940a4814b15f600c42a78a13186629a421784b9097a388c6e88d1f189215342da86630dce130416285c50a9222f42ee84fd1d622aac1c08aa9065e017436c867319a20a5c5e08001100224ac144809f0df2272c6ec8115042a061c08c8ab705660ada018cb1d092a072c1644017802e23ac5098aa906a630cc1978a69097a12e4325842f0fe2153416285c51ba2347c2da86630dce13047718eb115561964761805d0cee1b640d081a519a20af410a8bc11bca07044958b4110460cda00bcb1d092a003c1d683ab1bb204543928731040a0e0402e887b0ca6021400b82bb00620acc04f806f01ba0c9406b878b056d08166f281191bde334406284f31c56122c7228204885f08a43a887370a550ade20482b68837059414f4305805e1f3a102ce59154e08120acc159029a0c121c2c7930b6e19e200fc01f065a307a1a3c79315420d04500851d157a0d1c433829f0f7a15d40b185e0866f388c2c9854d0b6a347c33186e71ba2130438484fd1dc63b0c66c86e10b8a152445e8b33174e0e1407183470c22280431e8337197a1be42dd8dd90d5d0e162c98dd11dc6141414f8729157a031465e8def052a0e121ecccd90cb90e4e53387f0870b24ac535412982522aca1a3c12911b50d0e4028a13135a07cc19a43378a5e25ec495402f8e2200ba194c28509ae139a189c4b5155224e41218acf126d0c2627d8ec91d6e3b6c76389990b3900c615e8198802f0e0c45c80c10061005600b801513422e9210dc243048220ba0f3c0c50bf5073e49a889310a900c601880ea833f2aac3f4821a83370e0c1c9410f96fa043a0c5c863021d053e25d8385068d046e61385fc822b3764217410f88ea178a080caab04e21b1a076c8b3071d01d64958bf080c315cc08a402f831e1eb4017403390761a0a017cb5500ba086436d80331552018406f8a7901da3abc32c8f0d11d627e40178dd119a2002c624854d19b219742e586e507022cac619832f1c46398446689570ace284c03e8a7714ea1e146a484c1039e3b0c2a488bd0bba13f403a80331552018453c805d04321b6c06f80ed0f0a1e4c1c088cd0f4229d453b814d13f200bc595851d0d9e06bc0cf8101084e29244fb81e682031e4c02e819f0836109c4fb87c5102e091c080817280eb32f45e0892b0df2376421787250e621cfc087887b050a027c4fb8074821f388c6e885cb0a9222f46f28b33174e347c761856715522f0449586f91bb237bc0628e2b1c8a221c5538a411d923b6c2ce861f1dae3b1c75b84fb09161224533859f05be0c22080c51f0ed503b64668a13029a0ca206fcaa10cae1162030caab00662aa453c8953155a3c34758802f1ba21b6c668800b1892153466c865d0b961b941c08b2b1866017410c89cb065e388c730865900c223ac68f85490dea037c0a7814d0296278c6a48ee3115a016445e8de50bba2ccc27e8ba7023632f40078dd90231037e36d8cd1001631242a68cd90cba172c372802f1ba2) (ReplayFast.packedGroup 6 0x1260248aab11990126466801f14f22ab426c804915522b1c1c58b2b12a6000c05884a50f2630cc7308b5514ea29dc6a4805b18921c4455088eb197a3b8c7588a13009a33443d58675182223f41c28701069613e42a782bd057625c4004831d14060bb417784eb07aa272c587821514d2121406b8533081214f2026caa9065e38dc71189f1058a15642e28549117a37442ee84fd0e1e1cc47618d1f1e1a2f0449586f91bb204547218e59154e29040c38873173a3b4476981df0b76270c530404994f22ab45aa84d9003e0e2c3888aa100922cfc62884e9007e09d410c877d0f0a03041a7857b02f225041aa835f021e164428f809d15422ab422582791516052409184990a2d012653c8aad09b224e400f805b0f2615ec0698a79003e2ab426c80b518661e4c7308b5514ea29dc6a4838b0e222a844758cbd1dc6284c01888cd01623ac40368cd10f56304433a86eb11fa16dc380834b0a9e0a0414382bd0576002418e82f1012a388401d8083097e0e8c02680490195020e65e89f118920b142ac85c50a9222f46e885dd09fa38dc3878731155a020c37c800f0a5e2f5c047822881073b0c6e88aad1e1a38dc08a8e431cb22a9c5208873032a2f5c48d816501061e5a036c9f118920b142ac85c50a9222f46e885dd178224ac37c8dd90bbe1ba45568d1f186601b41d18a9080db37446ec85df189229c47308f0d155a38dc76180d5173a16ec0838be3011e07145de870f0e6221cc5208aa71cb2390c1418e2100b201b206ace611e1a2ab471b85e91c861c9c39883e31c42016403640d395561fa40978481013b2aac528879309b229d453b89570daa301c3c2809c819704d41fe83fa807700ec1cd8346816b2ab41c5805b1542032c4898b290172084c62780d101aa034c10b8281016a278c3db876709322b4a036c1470182030c0364147955a01641c5834506961d8414382f515160654137412f9272032c0d382191576171c3e7408f98be18c462e406d9516210a026caad099e127c220401f811e1c4400f87911cc2347c33186370b6a1b9c6a489510d3229e45568a131bca3c34771804d094a01b40268a79155a13641c08ba50b0209ec13f80c1176a2a2c3d3406d9ba2233432c882714021304758870909b225c453b8a7512a625942778a9d1d8601b462483811656147401889270fd604bc0e787ab0f4220342a7860119a2388c2b78cd909fa178c32e894103060d2c59980c30d39023e4668aaa809b007c4a886990f22284c3888a79155a2aa402688cd104e28045e384d911d229dc53a896500da0e0449c857b0a3a046414989271486185c243874b039e090c10c87a10172225c2f986a7157227fc348808f14b2129c1168905127e0b02036c5bd17290136554801f14f22ab426c833517962032016c41516860a7a00fc1af065e347c3318cbd13e216d43738aa114f22ab46f28f0d1dc638dc6a483f11ba2233432c84c11d621c240dc8c4907020b142e28549117a2ccc50f870f003e388c5d38e431cb20e947308aa714820ffc0fb81471d6e30cc27d852f009a0b9200fc3f11ba237946a48cbd13e206e462482c50b8a152445e8b3307021e4c53c8aad035e233455584a50cb20cbc55088eb14261c4471b801f1cb2390c2f480c51bde376437c800f12562f0466886a30f5619d447e84d906962a746128b1c803f0fc44668aab154229e465e88eb035e04ac1978e370cb237946a48d1f0cc627c42da86e71ba2130438481b918920b142e28549117a2ccc50f870f07021e4c55684a51d62209c50987111e1a3b8c1d28e61154e29041ff8eb709f607dc61987bf028e14bc37c8dd91bde0314036859f0b76334435187ab0cea304447e84d913ea16dc4a9834b0a9e3b0c1788bc7183e007c5768a0315e2231c3d48bbd00ee075c0164147955629e47868ee3020e2f8c0a341f794f22ab41ae84d91651051e5de81f715562ab41d18403028d0ffe26c8664828f2aac0958aad094a111c0a389d087e30fc44668aaa87e32a8401f81af14f22ab412088cd150209c41ccc0c10c1906be1cc88cd1d622aac5548a751272209c32c8dd10af61e4c7108d1f0cc632f44f885b50dce2a844758a79155a284c3888de51e1a3b8c71b8d4903721304624870907020b1427e85c50a9222f45998ba71c861c9c730873114ee13645aa8031094e04ac22083e3018a37bc6ec86f9001e24ac54e88c517ae2f045e383ad0756334450189f30d021eac33a86eb0c460d2c11481af11162b5c56f43e39d8638dc71587471c7e2a9c52083e310e613ec7688ed31caa271c208852687332a8401f838114f22ab44668aab09b213a40608a8b02010d1e37b86fc866f005438e433586c21364594414783a6051a192cde5184e0a0a0f9c889135a268c0f98538860b02e41f842c98ade062a15bc631078d0ace6ed8def140d0a2e32c8bac80f301e43bc40e99a6a1da469940bd933e02f407442838cb22e9a0f7c1ef036108164958d490df107966e88b9d0c7e17ea0d0c393051603d20cfc6f109f5061e7868aa9091613ec1e283e312a6105a0c1c5c5004a2dc20b7cb490b3d05a627e81150e4a1cc45264129954e3c344c4411388b60ebc05440dd942616aa054c14d07fd023e070811308d900c657080030062000c1d18ae1152100c6555896b1199000e0c78b6701ba16dc2dc82c70006))) (q (q (ReplayFast.packedGroup 6 0xaf217cc97b17350bde0fb879714c90bbe10782ee85eb07dc1bd415b858a25ec0ad42bd9d6e0af2094c70f110a1cc409442ef85de0dea173c20f154e0b9c1bd42f194ca07da177c63903ed0b9e43c81f6857b3ac455582bd11f618e40fb837b095a0b963a182c309963b0a16fceb705790b766f286590e110b3e1e28eca858729043a042bd94823b2a15bce451cb50a6672187268507390c72d426f8b6a1b9a116c5b50dc9002e00586e4842f1b8c372420f9e1a1b5a103cf0d0db907de7868a7e83df024416e41d9928225f41a541c595ca0d5a0dcc6f90f3104060808aac835f153c38a402b80562a820a0c1411549069e53c8aa48347260c552414f89aa053a0d0c6ff155506362208aac83030edc1074147828e2a92022c5b9008905e63768aa282d31b7c55240ab815616ba0abc43d058505460e48150815f20d4057413592fa2b2208dc11b064902ae1ce852e80d311fc5504031806229e45564061942625c2018c031002e1c443d6858f00c20b1c0554061802e05a401881350e22163c3d687bd0726299c034857300d6018459382d50b7a148c26c8bd907ea1ccc13387e30cf21cac39685a8826b299c38880690f5a15cc0b3894b142620142cd854f07de055c241844517b1048e188834a813b09fc19b403192fa00c41c18a79026a2aac3228281050e0272069ca670341027603f81d88063284c32c8de5030237440bc8e2114f23c345aa897d1a3e31242a685b50cc61b9c38880b9002e05a43308e61026a3ac45558c4f031a084c0188cbd058a17142a486f50e12034c04e8ee3041204ac253807f08823b0c09187f9163a2a7424e814b097a2b4c0bb409d874e126404e403192fa05a44a88030831b05a44be8aa112a200c600b8031016200720c0c97d06c22ca20bcc97d017213320b4c16912fa2aa439980b882d325f4554835d002e02e4440834b072200c41fb4135826a23320adc38d0dc1052627e8724828f32f416d82c50f56068c62441418c062f02067cdd1019d04d63888017026a242405c87cb008e04d626d80cd155104be5338393142d048e2a68cbd001e0b146ec818316f205a208ec2f91555046614c82ce821f02c42a740d7930a18a431640678a320ada014c067005103562d18bfe81a30a341dd40458d2e295a00fcdd11bca19640ad401794f2005c068801f019a2aa200fc0d1008a2ab400b801f071202e43e5828d051e1942069c3810172183c7688ed3177a1e5c20784110d221d6c18282190c09034655684d7003d033e6ec8b78819b02e426640cb8136229205ac2150b2901160dc80b5003e2ab400b838109ae01145958aa8808b2aac00f801712ae27e426b882707022a840a6893905ee1fa402282e70842191205ac01f002e2ab426b83a709320276550821308720e0405c84d7029a310c3228c4f084e002456984c702460334333407d94ea11ea03cc94106b22094407401794f2005a037c8910fea222201ccaab14a205043dd87c2802f007c4b587110f26007c55684d7002e2f2c1c088f5155209f404a84e9018603042cb8ae906aa15ec087851f0a3a2a840a6843f01521f3c5ca8455014a086401c8172802f01bc1c0801f155a135c03e87850b660b1c2dc85b709c61c044158079003e20ac55684d70a3a2ab400f89510a9e02744ef8a8d02c22aa440088970a0e2b04336801680fb01bc28e80030702007c55684d70f2601f44fb8b890ade02d400f8aad101a2aa400184a50f96030c06085970702135c28e89f70f262e242b78a0113d602c454688531016000440782430a8214344c340b59556147405882a9151901f64068aa9003e2ab426b828f051a10b4421406f8702007c55684d700fa1c04514801f051e2ab426b806f003e2ab426b865080df2aac023806e80fb198c6a48dd1186610ac2da8cbd073a171437284c1003e2a844758ec307022ab426b8f0d1cc21e4c71b89ed13ce277c53b8a7513b627ac5ca8c111892334414a892b16d222f42ee807d1ba23b0c55684d71e1a38dc142828f051a379432c8b330df2287c6ec806d1bde03140418aa707a619445558eaf0ace011c520873f01a501f63e589f701860304405859700fa007c55687cb018603042cb84d7070227dc6e88c33085616d465e839d0b8a1b942608aa111d60a544958b69117a17740a68ec31e1a39843c98e370932204c21c80cb1bca347c37c84330cb203445998dd908aa11745548e23143e37bc05a832f0e1e03142cf808305ca1b2455384fb0da2063203ecaab1d5e01f406785671552388c19786f909fa04546ec870f1c861cc472c873f154e29047648edb0b3a187c76b8ec71d6e13ec1728b9d1692081c30882df14d20caa069c2e5061101e6555811f0f8d00e60d48181044200e403c40d1917615f2067caab14a2301c36a40cb9542182c28281ab0ed6147c0b940b5989216ec1618bde80931c1438581ee803f012405a8a79155a007c05c837d01962aa426c88610e221e440dc811901a219e410c8aee819713644cf40b594f22ab402480b51552136404e40b5809202d434c882704da284a05acaab14f22ab4252801f00b2016c02489510d32280426c8aad104e284c4f78965153a249c067811c813b046440640839c6e020a04ac35f099e0d3a024c1b90091020e3a3804d1c8501b671b87270e1e390c1978e21022901362f486b70bf5) (ReplayFast.packedGroup 6 0x6ce55681b3123504761628d131866349c58685cd01d204721bfc0bb04590d4662f8c5d0c2218cc1f140118022063c552433d927215dc30a84d086631e5c282804b041a11a2187c35306a10bc61c1868106890046570801105e22aaa008cae100222a945518aab155a0e9c50a86a3094e15f4232872315aa29a44f38c4c84c71ecc3d1864880232a940088aab15c20bc2008caa30022098a17bcb210186030448d410b82162ada178caad094e0e8c3bb8aa485870b0c55542cf9546159401d830e858712c41bf4293865e0b3c55441b19d622aac5548e21023638ac14c8e3f0e620adc55382bd169e27843a180d59c96393419e820f125e0bdc1bd408f9a1630cc14a80e505250046551801106461a8c552401195562b8455684a704fe2a8c55280d5186610ac68580bb06d61d7c1168ae115562ab42538d1f18920e4c1df818d154619d47618e61143238dc7718eb104fe2a946a486a3106e1eac45480110d6206c43ed8dd10e46072c0e48a7514ee21dc2ee838d117200ec0478b25130e37645ce83ab0bbe1ba4182832b025229a40b2850481ab1a8c41b8aa9036201640e581c918a5023e5518d0b18922a8468f8ccf186632f414a839706d6344c6938bff01aa230c04782c2859f03a448c852684ff008455241e59d6e0b3c13f820f06f6159c1784021831e0082062cdd11bca2ccc32c8aad003e17a471080cf001e2052010c021018a079457083f081ab2a8c6858cbd1542333c619829506620dac6898d2717fe26fc06a43f19272227c466896b1546286435188cd0f562ab443f885f030230521cbc0e512de0cc21c9cd0b18660dac6898d27085602ec3af8185072e0e4c06d43178d4628642b1889a83cb2a8c351831715c22ab426b831715c225ac0628ae1155a0c5c0f283b707722ed20f2caa30f561f6c29a8a1b115219d460a81e50ff620044cd8a7b11aa106a0f2caa30f561f6c29a8a1b03ca305218bc0c515461a8c4ab855483cb0cac4008a6914f63132062c0c515c200845518a190ac6015c0c78aad15560e8c54840c595461a8c5708021018a2aac55683a7002224e455187ab094e25ac23284d714d22c5450d8675115223540b2829f082a1fec3f186890a8a2a8441388a0818b00845708011154628642b187ab155a2aac253818f031a3b0c33a832311520c5c53a8a77007639840d88eb11c6e1964619842b1a1602ec1b5875f045a374437a8de50e12352445e8b33143e1c3c3988d1f104e2a8c50c8ee315562b845568ccf0e460e3465e800f18820a546ec82e703ca37bc062850483632ab40c68aa314321eac58e8a9d17ae2d74626880114f5031646180c480232a8c50c87ab155a2aac0c78bcb0362000400884dd08f22a820d8caad176a0eb43d340c99c6e38ac71f89e10b320cf406486c903620a2a1ddc2b31c5502166f28c27064a0c147108085019d0e6e28280d70c0215dc49985e68727023c5c0436f882a217414f4171954210dc095897302e20cde28f84c485271f4c07183ba845f1fa45048292804300841178aa51199027604e8ba4845f2aa45708aa500422a8c3d58aad095625ac26b83810e9a286c33a83370e4607243f7898715d20edc60a8807063a0bb41174337955a135c0c08370818f031c17a433198660cc407240d59a1630cc1b58d131a4e0cdc07b81051186035219bcd0b06d6344c6938ccf052a2a8c0de86a5066d035630880d4866f0dbc5c08bfe866322bc2d186a5020a1842161cd0b199e2a8c5ff8c5906dd0a2e6f2828a84ff159c161411d8c22168a010caa5023a00845558aa30ac6063c3918aa909621a4c249837114d225a453d8801152d04760108721154900865708aad09b22aac13f8aa515c22ab455484b11546008412083311542112c008811d0d0100867118c330856342c05d836b04fe2a946a482e10ebe22f416e84fd15c22aa400f8aa3155612c455680210d4628642b18eb10f5622ac18480c301820184545839286630b1c3ca81a282a71e540d1402195562ab416383a709ea072c3d5847915420bac0a980a1004215fc33c427f87e22ab426c8aa907360fc45568aab04fe072c0e48bf484ff2ab4554824106620d6413f841d066d0fc653c8aa487372b8455684d915560e6c5708aa915462a942838a691432254c55187ab0d46279c62643e38c6a154a1e6c669161a18f41e2cbe303f90eee6858b4917020f3211ec23d11410e6e32c8dd11552388c6f28d0b18660dac21580bb0ebe08b46a484c10e1213f445e801f15462a942b186a3104e28647718aab09623ac457087ab031e2ab473088ab0cea0c5c1c68aa102560c245e38a0307260e8c1d58ec31772313471b8a69065e2f5c1cf87a90252065403b85510c150e4e19588df14d20fa462643098cea39840c787ab1dc625a42a784ef092e29a471b81650eee0cbc2828308871b2a943ca81a309fe16dc2a7436b88560daa1c4caa10f3a01a21c2c3810c1d0d7e5c186cb154e2d3c177c72513c21cc475b87431d8e3b7417743099d8604a2062ceb1025222143058aa70032196415e80e5018a0c221abc5cf0bdd0be617c839c869f3b8c31c43479db6187a19bc4a517f50bd630f82f4866b03943bf8578818f1f9c0638b0a8623209c28d42f5840e0bd2173cc271bb201b46f78731018a1cfc04182e686132d2433e89e0860b19642f442bd9d62)) (q (ReplayFast.packedGroup 6 0x347c0028dd1186610ac68580bb073a1d7c45e837f098217746ec85df0dd20cbc1058e37011a3b8c6248ec30cb20c140948ed11da60f0c20680630012054a015ce21022a05bc5bc8b9d00b6023c66886a30cea0e7c32988b90576072c04c89cb07aa00dc1908bd7031205fc0c9808b0a6605dc507802b127e050a084c38b155a2aac05583ab075a1a044b4808d1272048c09588271426004455284a70702299c02b8343054e16e428980af151606545f081eb01320f5414f876d150602442c3862b152502ae4be8c330856342c1bf8dd107162ab400881231a92130455581091a3e047445e85dd011a24e4475812b02c6209c7718aa5094e31241b887a706562c540e58a69036624e44138a130a3a1e5434c8a01037202ac2ab897110be043a0d9ccbd001e06cc0848aab02460e2c556820b065612f424c8c330022352468f811d117a058c7718c491d86196400281528367376471085df0dd20454036816f16f22e7445c8863011e334435187ab0c4629dc53a83f30332073452f824b04861e04501882e81132aac22183d707ba0224203829c82df38dc75880831c560e9471f8e6101ab3b0c7588aab154e2d3c3a180d505dd054e1978e370856342c1bf8dd1098217746ec85df0dd21c3c7588aab1cc201643988de5019e0b9c0418ed11da6174c55389c5081e2f7c15e8c3f0b4605bc0cf410992fa0e2c5568011024635245558d1f094e2a940b1880514ce023449c8a1300ae1ab40dc8cbd000a047445e8dd11bb2177c475856319a231240478b75060a30cc2158d0b06fe13042ee86e9015e209c2898be10a7602c41538e610cc204ac7718ec30cb23ac405081091bca167c7168b83154e2d3c17786cb0d9a38843088687044d04264358a5f04862c4a046c97d07162ab45548e23186610ac685837f1ba200446a484c11556058c4138a131dc62a9475881b51c6e0cbc68f811d117a177427e870f011a25a41d58bc7072e280465e8005022a22141d2810901460a1c0678e2b1c7e0f44730818682130e2c5568aab011a0eb41d5898681472ab41d58195151602640d9408d836a38dc554832f1c4630cc2158d0b06fe37441c58aad002235242608d1f023a22f42ee84fd0e1e058c7718aab154a3ac45ab87a70396023445c801f02a6221400783a5019e38ac71f83d11cc2061a046c38b036a38dc7118c330856342c1bf8dd10022048c6a484c11a3e047445e85dd09fa058c7718ec3155a2aa419584bd155612643d38b57065e082c711812b094e3ac47308ae9130e01641a9864b0f3608e4113801f060e1bec04680a302520bec110810903a207545d541b59cc2388c619842b1a160dfc6e8838b0022048c6a484c10176058c509882715562a940da8969178e280465e839d0ebe22f42ee84fd155223ac7718c491d863ac419780591a3e007c279800519a2033c0478e2b0b3e0d7a0dcc827142614743ca8a01153625c4121896712ca0f7c3f586870a9506d6554832f1c460e2c5568011024635245558d1f023a22f43d38b5703962a940b1832b062a06d445c801f02a6003c0678e2b170632f4619842b1a160dfc6e884c10bba13f4391880511d6209c77184a718923b0c7588e61154e2d3c17786cb0b3e023c6688b850ac6212c18441539c4630cc2158d0b06fe37441c58011024635242608aab1552347c08e88bd0bba13f4197801f0e4a2d5c39188eb02c6209c7718aa518923b0c758851d0f2a29d434c8a011cc201840e7873114ee259c4b287eb02a619e466887a105f21804689873f1a4e083c1bd81f70c723b6c5a78aa7170638ac06781b9161a0f34196863c836b1e6c4c3412382c6209c7718aab07162a9455684a71d8619646e88eb1186610ac685837f01762a8465d83410a3a1e5453a869914020e74730806109b223a40e7875f14ee259c4b286f50fd6152c49c89411552388c5ab81c903962dc412b832b15d2347c6a485dd0f4222e400284fd0c023794173830b02460c0411c839682c72aac008838b155a129c1d381f51272058c09584390a8a0684235882701122a6c2328a69029a24e44f389db12521314479851f055e2fa20b1c1f512722a94550851d0f2a209c22c83410d32280418d854b08a2142429f81630fd606d40f087850ea507d61c58aad15562aa45a987ef039607241d384d7002207d417581a1072e170412189db08e60cda0fac38b155a2aac5548b530fde135c5528aa10f2a0e044fb882713b627b44fa81f4861f0de4187438b94f22a920facaa10a3a07d208ecc49186610ac68580bb0ebe2e2c08e815b065b03a458840ab8a3a2122024cd0b19760e746898aa101560ef4024420d88d22064106832c866309d40cc42939c6e0b9c09482931619012658689bf1a1619a458688c300910cb604888ca85ff2a843ca85b308d2150204bc93900222aac76883310782274c3e4851f012d082e105844906b6128217bc82d089d09e671f865916ed07f612182fe811b2aa4258808d065a0bea08ec42b1a1602ec3af8b8b078a056a085c27507162ab426c84e905ee030406181c904f104267688ed30ba62ef42068109021500166858c49058a344c6938c33023a2c342e6800503fa2f8c2d1405987162ab402c8397068a1d841438a8b032a0e621cbcaad0182030c0ca891a8727030448d438d88b22a8403486b509b21cbc0ec88210a81) (ReplayFast.packedGroup 6 0xd141b68a3d01ce10f408b80ff121a0f2c56982b514ee04fa047c12300222a944668383050a054a034caa5000a2a8c3518322800b004455288cd1cc205a47108c330856342c1bf8dd100c604ec6a484c1017600445528aa902c632f41ce875f117a177427e81431c6e23ac62481230ace3b0c142845f065206040048eaf1a3e0db40028435087a376408a806d0e621cfc0848cd1021e023c4428b9d154e38ac5a78e3f1db6278403482f4821306042468a690e1a030c060893912ae1eac33a8a97021221c440e4169824600445528815030223320a1c011154a050c4664163823e06ea0a1c13b0246050c0084153902a09741a2414388be0a1457f8181102a123455483150fd2065c165413b8706048c0088aa51546285435187ab0cea2cb44558aff068a030406188cd021328540c08ab5102a17fc60a84b515521eec4cb87e90211048e53c8aa4824319dc157831e821f05340908333042a0f2a085c7e9148e26cc58f41098aee06442d440c9936e2eda062cd0b156e080c0df86c28133256451c817a810f0ee41db89870ee2021c61840978f5619d450d8228811724e44af8961052e2c9c57540699d6e00aa031c4d900222a840318aa9104e0f9a031c06900c612ac42c406980c62a8428e8011154a116432681bb1552205403482c70fd60aa4239842d119901a65528011119a00445528aa108b219340dd8aa900c620540348941085a2ba2034c063154a004455084590c9a06ec55484df14d21a643ca80690682255c504851d0bca091c09d87bb053e150411289dd1359018e53c8aa480573b0c2b388f88047342c65d8d1f0b462a84229863a802300ac556802301162a84008809900562ab426c802b1556008c031408b81161c8c5528795012e16cc5ca409780562ab45528aab094e025c1d18776812f00ac55684d900562ab40088aab0046284c761808b1a92347c08e88bd186610ac685837f077e026465d8005017e2a9434c80970702072c0e489a1189238dc3ca8723094e3ac45e581a30cf239845d28095130e2ba466887a114ea042c71083ab0bb208cc1aa82951bca13f4192832b100e0c1c19a8a69097a392c4428aa7169e03144f38ee3036204a415985d3177d03167588e371c420c9414c87311d861d0c6f28aa904d232ec5568aab186626b44d185c90cda34d41a88b49056603240d88eb71dc63b1c47d89db05a60bd40968ed70ad60e6a04bc02b155a13640158aad1556025c1d18a90813300fc138409780562ab40458023039607244d08aab012e0eac4c3409780562ab404581cb0392008c4d08aa515562e9455482e90656025c2a782a705120c542ec409780562ab404581cb0392008c4d08aa515d22e9455482e914ce30141a1859b14261a643ca806b14020a943f589710342147449c806902ea091c09d836e811b2804030408b80562ab426c802b1556008c031caad094e0dc41d683ab1769001e0e080070c0101662d987950a0500de11b83a90e2d00ae53c8aa4804f07f417d40238046009c5558aad07461364548402794f22a92011c023155a29e4552402392fa2aac008802b006e284c55285b1004e015c71b8d0b18660e043d680630116023465e839d1a26129c68f8d2708560dfc6e88d49098202ec3af88bd0bba04ac77185b31d8619647588b551cc202641d583ad11d20e5c4c38a030696008c5558011005600dc5528b551d620e040318a130f5a022c6a48c330856342c05d808d197a0e743af88bd06fe374426085dd1a26129c68f8d27004e026447489f3075a0eac4c38e6114ea29dc2d880571c6e24e40958ee30b663b0c02c88b91c42072c1ea84fd041a025c04886190c9204a408a8b0d1a6a197c29d81cd0c36251c49040239bca2ccc50f80c507560e5c095820b00450316710801f0526025c00780ab819e06c204ccaa51cc22d5453a8a77142616c402b8939094e0e043d6808b011a35240958ee3104e16cc7618dd106e20cac58a800f04ae29a40b483f31bb2177c37480990ec20e5c52f8243018a280c4eb88df0f0224a428f80ab049503164138a1312e21314417854f0ba221ac43285890c2502ae4e984148133209c50986591ba2379406282931da6180410889470c8e0d5a013caab006e30cc2158d0b06fe3744008802b154a0e043d680630116352426080bb011a32f41ce875f117a177477185b31d62388c27e8aa904160cbc711812b154a1eb41c08a7714ea2d547308059003e1c94398809907560eb44748397130e280c1a580238146009c3b2835300461e0434283f3035a08843da409995520cbc71184a70f5a209c1b8832b162a003c53480cf1c562e0c55381871296163c381886e811b1eb42d987950d3228045ca849111d22c52045c8270b662a8417f87950d320764248825701860e4a031c8270b662aac26b83a70afa2c543f78b9516760bfc0a681a10afe090c28f89db098900de53c8aa4805725f4619842b1a160dfc6e8838b155a00440918d49098202ec0b18a13104e2aac55280ab12d22f1c5008cbd073a1d7c45e85dd14060eac1d68681011a23ac0958ee3094e312408483811a3e00146ec85df0dd201b40158dd1071635240b18a13104e2a940558969178e280465e8d1f000a376401b8aab00b22de201bce611d620e2c5568011024635240b18a13104e2aac55280ab12d22f1c5008cbd0212)))) (q (q (ReplayFast.packedGroup 6 0xce41389f901fe02da004c03300121364008874d001200cc552869f0d4628644088a9080132a9400880091199028e41388b908c603aa034c82713f22a841a080a300f22ba2004caa50022048c0348aa90fd227e4509800880d300cc08b8123100a001453380110ace3b0c6e88aa3186610ac66882f91a1602ec3af8b711bca2ccc1bf8d490982177432c8a1f09ae1fbc68f8d131a4e07245818e61154a27e441380dd12ae284c1248a79137230145748941016e2c34067830500c604e44758079197a0a540728b490b3e38b40438aa707a61cfc0a080691c4505062b38ec309ae39840478bcd1db60bd40158eb71d5e04ac21c8609130d04e6550845912ea2a6a03cc9410a3a1e5403c87eb0a95048e5528a7912d5045e01980050fde07245528011022e04865338805027220145338aa308be135c0b6838305e22cec1db823102420e0c59d87951412091c0914121954205344fc8957024604845dc4139955224e417487e9043e27e4625868b052e1f045c74123849220c208bc96b14f22a92075c38305e22cec1d98255032e08d2019c0331549038e509809e81af29e45564005800a2ab453c8aa481472a843268458812314743c98ed11da6077c06b8505138615d42f0886d0ee609aa019ca79155900b6163872e800b00cc552800509b229e43634005805a02440198aa509b200144b48a7916aa2e6409c4091806600b40028aa51546024400b84d914f22d5c55487bf024502460198aa5000a00b455189690746005c3368bb880672aac002803303c62a9426c80a315560014016865512d202441d789b70b7e12a453480c8814729e440a409195562a944664033800a2a9401684d9012200145528017154600b4555865512d200cc0028aa5002e2a8c55585b703020c5a019c033075e26dc33585bf03f614ca048c23b0e22005c551848d14d21d643114033802e2a8c5aa8a7514ee00ca033c22b02a100b6016806715c213642be4067805a2a940338a7909b20e0408b4067805a279c5528aab09b20014554804714a2054c380838080672aac4fc8793107a0e54593856f00662d92016caa516aa29e400284d9030a00143318c330856347c1378aa51cc22d5453c8ee30f2613646e88d4909c213040b7817b16ae12944b483a307560eb42498ec30d0229a4413806702f6136400284e102de2a9453c8b57075a0eac3408827094a124c53483a312d21c445aa878502ea058c00180cb04ce0244002816f09b22a9453c817b16ae0e8c5aa8711094a124c53489690f0a058c00181751046209c01682e3050e2d5c1d683ab0d02028a033c7cf182208645518cd1002e23ac01782f902d202c42e2838304ce016c2a4806701d622f40718105157a05fc16885dd0ab6141465e8e23028213f449586f9022a04a47588bc31425061655080df14022aac0848aa916ae23a209cc0170a1605d2084caa10a3a1e4c49c87bf0aae0422065ca13025e20144444091954a2d54002871109b229e4252849314d22d5c1d189690f0a058c1d683ab0d02209c53b8a7507062b0c02d80cb01222952065c5190f2604e456f85e110aa18c44f980cb01e500b6509802c82ff1ff4035801d166219cc4ea8223134d05ee0028aa516aa1e4c55487bf02f605fc552800515521efc2db854e82ff3044551801705d2153a0bdcaa5000a2aa43df816f16aa29e43c984d902f62a940028aa90f7e1c445aa8a7909b21e142db817514ce01ac00e81af0ce61cd43a8417b98222a8c00b817b003a30120bdc3a31205041e5548377020d05d63888017163a29a425f816282df2a940028b5514f213640b7817512d220520bacaa516aa2aac4fc806082df2aac3c981e3002e2a8c6088b61107905a61d1882711d2284c40281f282c72a8c50a8c4c82a72aac3c98aa90af624e436a8367079e164423841518ed6202c14f410f955627e452889390fd22aec40d83690daa20bc2898245021d050e38d87ab120d04fe2c3875b14d904ee53386750f561d52091c5a50039045e40a842d02a502ae6f280aa821f1fa4528864f0caa11f414f410b9cc20b9a084caa10a3a02cc50082f7052d041e15f868e81df30cc1b5862f1256317c62e81070c5606f2045c7e914a224e42bd89f901de022c2c281ff0c9e0fd459388e31576144c1f740ef8a3208041e340e787f22a82069cabd0c21019e38880ef01a613dc033829e800b136400240998a76228c32f408f8d962672043c32f1705018e1978724800b00440028aa514f225ac4664005810e388400286591bca3744619842b1a160dfc05d8011155208bc65e839d0ebe1bd438484fd011e38dc413893913f202dc6898d1f1a4e061400f829916662a944668a13103a02642be8eaf113e224c031802111d6159c7618d49161a37640678083074a1cfc0738381030229d453b80470bfe300c3808c0681cf334414a80e51692167c6178b4f1db60bd40158eb71cc2067a043c011154a039c40a8087119903fe1c08b3a81cf29e4552408f942600444fc8aa5011e2a94002801100c623344ab8bb90cee054453c84f30042137c40a8157085a108c1db88cd029a287434081ad03520c3c110408f955201a63f480099896015a002c011154a001414288cc800b004455288cd02461274008808f15521fa40348063154a00142d9838312ae27e40a6845f0652042c08480090302) (q (ReplayFast.packedGroup 6 0x12dc21a8055049a04cc19f81030f1e0d4c17e4033954a29e4556402580122a94012806700122a9400b8aa3004a039c5558033094a0084002872315421e4c3d5854709b21a3434a806914f22a92034c953143619d44548827116e1254534862302ca17cc43384190ff60e1c11e89a480cf04245544033954a29e455640259c6e00840028067154a00cc004801702f2003c0678dd1186610ac1b580e9030619642e2822d004a1bd42ee8de51666287c3918aa30f56207c0368dd9009a020c0348aab1d62038407b8505010e38847158e3f155229a453c83a509b2398404583a31521022e06a8ee3074e0caa043ca6909b219646f28a370a0e254c7718ec3021501a6391801715461eac40f8a6909b203dc0be8aa90286233428380690bea0602019c42900122a9400b8aa30042286c0338c3308560dac2e2822d1c6e19646f280051ba21dec26c87ab0cea1bd45b887091666287c0198aa91c4224e42bd801f010e3b0c0458565011e3ac4730809100122a9400b8aa30f56001426c87930e4619e41c087ef0e0102467718a75015604a453b8091001d023e0048aa5002e019c0198aa915461eac26c8aa5119a00243c980050e4619e41c080470e01022e0048aa50f2619ba043c06709b210a425f808715560e8c1954087954a10a44b588cc8067008432c8de51ba230cc2158009154a005c1b585c5045a1dec37a8709000a019c5b88b33143e2a8c33a87ab09b210a42b18ccf1c6e1e4c391832f0e1e021c761808b15563ac4252803301162aac0438009154a005c002806709b210a4391850714d22a8c3d586a313ce058a019cee3104e1a8c4558a7514ee0e041918e6118921cc447e81d9069600cc0778d490cf21be42db8dd9019e0b9c2a780830a0a15a40b18aa70aea1d6c61185ad14d2061c04d8c1681170024552800500ce233400b8aa30f5613643f789f50f9d021e552806709b210a425f8543155625ac466406995461eac35188ab102d019e5708aac80c719b453389b71426255c491405f810e2a9c03183a5011e01a201aca0111e500b655181ab14450086016802100120424552402d80be136402f8005005a0a1c1408194805b2a940048793005a1a8c00287230f5623f4590402d80be00140168281050e0652016c02d058e2c82016c0050012008455287bf006a017c0168793101a15ec5cb8aa306520ba4035854f05aa018450181e8805b2a9401a8009155600843df82e90b42022c1c1802d021d017e5568a79154900d601a84d9000a00245528035002e2a8c35187931822218c1438281032900d65708aac804300840c78aa4804300d455280210d4600243c980050e461eac47e8383068a0a1c1408194806b2a9453c8aac804300840048aa515421a641c48a010a3a0d040598aa3002e1e4c0028723070600d416385b709c6209c0b08821157a099414f857514ea29dc3c285e11046189c31484d2806b00245528021154600140518aa107061a641a087930e4619e4017838d0162030c01a8281032900d6500851d00121e4c59d80b7105a019a010c0a3000a0084171828705020652010c0a3000a008414382810329008655280a30012008453c8793000a1c8c33c821915560e0c5548ae9068a0d6c01a80c315162c242528a8b092a0dcc551805b0332278c02f819d034a115c0d48220816f00243c9851d05922a32010caa500422332051c0d7154901a60f282bc809f154c4d7403398660a5431e80d31979008601084d700662a940b68aa10a3a00243c98341140227ac1428067026100ce0048aa50f26008455480050e46135c0b686790432013c551803300b6017c12f403395460ca45518009154a001401984d715560e0c1428345006a048426b80a2809f002455287930d463042019caa50f261c8c00b8aa30d461c343d588fc805738dc197888480432b845564009802202dc55280050e4600840278aad160600243d5867514362ab449c88cd12ae209c40e822914d211940c04009954a004405b88cd009e2ab426b800500121fbc3e580c3094629a4010822f15422a8c0a68a1307021c042b38ec3186610ac68580bb197a0e743af8b71001e37446ec85df00d2033c041837f0dea1774374806d1cc22a9c1e9873f1bca347c4758cd1052a03946a486591c6e255c0ae803301922d2435486110b3e067c5e68edb05ea00ac75b8eb91d5e0b5c21c812b067a3122034caa3154a0044466804f155a135c00287ef0392008449c845f130e227c1298196809f29e45524021954a004405b88cd001200143918aa9070203ac55681c903961fbc26b87cb130e2ba406183b70042334450d8ad50cea305440380ff119100860048aa9186610ac0028aa5002223340758aad0fde0e0426b89f7009e008417c8011016e159c761800915520cbc71b8c33000a342c55288cd1c4603ac55687ef0702135c4fb804f085602ec3af8b71003e221432c837f1ba235242608de50e1213f43878e61154e0f4c39f8d1f1a26349c3e580c3094629a40e48987076e255c0198069161a033c5838bcd1db60bd40158eb71d5e10e43cd823907c226e412d40ff85da0c72027caad09ae1fbc3e580c3094629a40e4898715d20e043918253009e090c1768321013603fc33a864281ff2a8c22f8197059503ae53c8aa480931e644758048816f004405b88cd154902de4b58a791549) (ReplayFast.packedGroup 6 0x5400888cd15490056552801514f22ab200ac0d3154a001400e80150b7216dc1638ae10a9e284c02680d3003a00145528015058e284c2dc85b70a9e0d640c78135174a13a40538391135200cc55280150b7216dc2a7801d000a0b1c0cd8a1306b204d4069818f09d20e444028483174a26a4570806300aa299c4d789b500910156551809d000500ce5558241019e00cc0018aa2809b2a8434c89510b3629f4136818f14062aac5d284e904820e4406789a91546000c58283e90a8500ce1618004802b034c00e8aa5000a1f3c3d58aa3005e15c40c78a75174a005402a803307ee2aac1c8839709d100ce002801d00aa034c55287ab154600bc5d283f712861ebc3d084f1013a0372014c0c109d10076552801d0f7e2aa200ecaa5003a00140c78bca803b2a94069804d15520ba42a780050f9e1e843d7802f0066027c55280d3155200a4355801c805300140198aa909b200a449d80b280532a945548a2d154a1364069804d0066016c00287cf0f56086455482e90a9e299c5098805005230145dc8b3114fa0f9407686c116b1027e5508951151a063c53a83ef013e24ec059409f81a6200c4a88aa50d322aa4174857b06ce284c2cd85db020e0944127888e8053016c231819d024a00a2019c005154a034c0268aa9006624ec3e7802f01ae2aac53c84d915d209ec1fb8397070d00ce5098aa501a601343e7802f0f5e1e8455482e90a9e15ec1b380cb155215ec55287930b220d9c0698805142601343e7802f0f5e1e8406b82e90a9e299c53c800509b229d4019809e81972a8434c895114ea0fbc2cd8b3d0bb6032a04fcaa9180a027c1a183ef167a0fac525826081af2aa417486bb01ae166a026caa309b2013206bc6bb01ab057c14b4027804e14ac35c40d3954a063c5528017009a2a8a067caab0cea285453384f3188a248a065c251020d020e1d5827280732aac4ab803880f301e457a8082819323b44428aa7016e278471f8b770cb1031e6f283ba816f2aac758809080a7014c2b040b58b3604f2048c2df05ca021c1bd81f7011602442658ec311c102ce13a8afc81632a8c66888eb0c7502ae21582f906d5028e320854d07b1024676e834e811f3b6c103408b9db60d3a043cee3041d020e2fc829880fb13f414c40798bf21c92036c2d9051501ae1b281c480931c4409d402180420122034ca791549019e2bc80da804300840b5405f877e0b7202bc2e105b901561c18a72809f3b6c063404d800a2a943d58bcb0f9d00ce55583a3007e0402014c38304ea0cc40148ae8805b1e542d9853114f62e52014c46300b60ed412a8118804f04dc33d400995421e7400440258dde1bcc209402182b60daa004c69b12f100164138025001200840f18aab154a2aa417487bf00660014391802914ce284c00e806b0a9e015c33f8673035e2f1c491812d1406009a014c009154a00845548109004a078c55582e90f7e00cc0028723074e10e45338a13003a01ac2a780570ce606bc491812d004f10141ed831307b90086552818f0042209c0128aa50012001439180271732158c3d58839100a299c24b8623025e29dc09d84c90a9e29d43ab8943009d009e0108029104e2a940198009004a00143918aa3004e2a8406f845902120d0428e869914022aac0e788e9094a253c016804d0eb6161c41182910f421ebc017805514ea02342618ab9131e1ce4160404d9556129447484950a3a105410d885512820c2c180402d94f22a92013c0091546001401980210052209c0128aa50e4600b4033806d00f200bc0588027100a299c50980f50b4a01f2013caa5005200245518005004200940198ee3186610ac3318cd105f2060c6e88d1f04de17143bd86f50bba00b4033806d00f200bc05887ad18923ac425288eb0cb237945998a1f104e1c8c730880514ce284c4588467112217cc20a86110b0e18f43898205003a37640678e23009a38ac02f859f00d232f434c8a0100c223a45788785061623c42a781ef004d01f645884670b1a23bc14b854f0d8a0e3a03cc4a51546209c391812f0196000c1d1854307d20f7c46f821a80db29e455240699a9216ea033c029119a2a9202ac827112a2834458402d80522a944668aaa8053209c5528021004a00cc26b80290f560024002872306c620140978901099100a6413802d15421474551805500ce01a45528009000600cc1d384a5004a299c0108805000a1c8c50984590682032c4588467025a105410c85f307220abc2ba8587052219dc0368427084211dc1eb823f086200a2036c009154a1e4c59d8b88805b2a8c02a806700d22a9400480030066009401080051426209c4588723025e08642f98aa30006299c058806d08720e9c5338805055e161c1488677005a049c4f380e280db10541a18c0101e901a6552800900061e4c0ac8033004200944028aa5001200145098827170e119c33686730722075c3f78acd167627e406e807912ee05c2033c95512a601560128955004200240028033154a2aac4028aa30e46209c50980691556037c02a806680d3000c06e80cb111226cc3d087af00f9015616389bd0b7216dc55187931556056441385a1021e2a8c22d814f075e1fbc19580550fe612dc05a406795461e4c5558159104e1f3c4f3810f04320156551845b0c42053c1d781dd03ae074c0ed81c903961fbc19581570fe6))) (q (q (ReplayFast.packedGroup 6 0x4e55186a312fd004600884d707021914146828f00e22aac02484d700220e04322828f051a01c45558013008e2aa2024c0bd008e2aa2009c0130956135c0e48048806b00d404840298e222a92002c029000900c66688030802f01ec00b40ab95e22d12050c4bd006a2a1a045c3ad006a1e9a043c2130023004400a40858e7e021c04580a1010902a66688aa3003a06da052ccd1154600746858338814300d40fb408f806a023a02cc03500b1021e01a8086813f00d405b409d94f22ab204ac0350319024e5708aac80e300d4328406d806a1b1a034c035118d018e01a87f880bf00d4548405b806a126202ac0351629013e01a88c4809300d455a4045806a0caa021c035091900fe3d685890e9d00e64f188ce806b29e4552401189ae0042018c3390ebe2e2c16d80e9118600d2017c39109d100b633a8164803b007400140299ba21d7c42788bd003e04541be88b9161a0d24013c0e91186229a011c26f045a198c68580ba801b129c006401d80622a92008cae1002a25ac00e8aa3002e000c3a68010803b01a400b8027154a0ba453380030022255c3308ec3002a001413e8d490ace30cc2158d0b0176085c4028a131316118460280dd14ee018c51a8b911cc223d466887eb0c220a9c0578e2101562d2c29d875f0aee22f40148aa1197a010c0a688eb00720a546f2805f003a0154624811b016205240638037154e0f4c39f8d1f00da1b2c4f08bcd009e3abc1d38023014100a600180110f2a144453a856d0bd5009e554800511ea0052001c027155200b400182c7002a001413e87ca804f000c002801504fa0b1c5174003954a000c0d38aac8007000c55187930d463042004c0371489000e0138a13000a005400181131542012455484d704fa005c40280930e2225442cd809d15560e840178883008a0e44546800102a9000e0148015000a09f426b80091556284c1d3800300922aa400b8805029a1c5c12180ed14ce024c59882d5106a1f5a014c027002a001413e84d700122aac50983a7000601245548017100a2a8404989510b36220c0228391151a000407681550abd002600a8009002e012455480271426294400184d7000a09f4402803f13d6220c1c880290b2e02a4052824307222394597400980922aa400b898b12ae284c528857b0f262a8400486570d3227ec38c873b063207c43ad86708093005400288f4805f2a943c9802f0cf100e61c1801509ae001444c803f0052165a013caa5004e041406c80f7002e00e40248aa28073001400a8071116a016c0fc83b707720cc2013caa5012a00e400a89ed13be2aa42bd800504ee1e4c04f8383016600141638785069a009a059c09f15461e4c00a89ed1821027e02d8071012a005400b832903c62aaa01cc015000a09dc45a8863002a001413b88b513b60254554803900e2016c1d3881313da2a8c55287931821025600a805b0c3a0012038c09500e222d4002837d14e501c6082801701b22a9407b8aa91542005403880491545027600b800901a9025600a89ed13d6279c4ed8aa10f3a22d404a801513da276c550879d00b600143508520812b2aa42bd8aa500e22a8c186862508760a7c04a84450fd6304204ac005002a09dc00b83ef0a22062a02dcaad14f22a92020caa10082070c3b3402b8056016a047c14917061cc4553873f169e021c04581f7010b22d41bd405b91da016a041caa30aca1bf43ec406794de0e1c42d404d82ca013202cceb1017e0fb402c406595521c4450d867514ce20141b18583025e04fc21287570eba13243aa84e51286252447789bb057e17dc28040598e62016202dce371c420a0c13c405982360322027c7e7009d013655184150c0e20fc2968b34806f2e0c3c682b6805b2ab400b89630f9a019200bc01702222a92011c015006e0012010cb770cb1005e00a800509ae005c30e8aa9154a008444c818080432a8c5528015004225ac002801709ae1c3406080c3009a165c5558ae7142a30543d5832710f5008653c8aa4802f005400b83b7000a09f426b83b9130d005e04f8aa5002e0044002801509ae2f2c0418795016609f43e58ba515d22aa449d8021072e255c5098a7714ea1764150825880433abc04f8aa5002e02cc00a84d71a3e00b408e8c330856342c1bf8d49117a0efc16e800504fa2ba41aa8ba5155224ec1c080951c42312419584bd14d200442b3896b1d862f2c04187951cc238dc4ab8a1314ee29d40ae83b10542184402d853307da19d43988cd10e7e18f40338021010a22145538b4f011e0dec0fb83471dae23844f08e3f018e2d24011820308aa02a2016caa50166005426b80051796020c3ca802d162a2e52016caa50166005426b80051796020c3ca802d102a1c8c5ca402d813e2a9400b80b3002a00444b58083155201643d6811f000a005426b8bcb0f2a09f433c802d013a1c7c42b87e1016a0e043e485771182126a059ca791549027e041809f1549029e05185ca813f09fc551868d0f3a001400a84d717963042041c0a7002a027c0c08005002a09f455084d7089a10fc0a680a90656117422a84b906ea06a40b9808315d1029e53c8aa4813f001400a84d7154609fc5528bcb0f261a8c608409d942605745ad408386b20a8c5a8405b9c9a159442388d311a228aa02ac075006501365568083072d00ce32d85cc803b059c4c58296802b) (ReplayFast.packedGroup 6 0x124599865900860284027800f11da00240f38731003201241748006803338dc0158aa7169e00d404285d303be0cec4f08e3f16ee388406640059402001c5a28d491cc22d5453a8a77116a02b415580031546007468580a519a2012400a88271a3e29ec00c808b094e02545c68ec31bca284c4668659011a23a475880ab0142016c5348005007e0b340e6840a800b312405c838116562ca449c80a3070a13a4710875f015e213c6e88311000a22f40138b33161a006c024801506c20d746e88e2111da2e9c03c401b91da1cc45bb8037154e2d3c04285d3177a0144035401995562332009caa1140627e446f8303021900260f38078800f22d45a280131892005416a8007167e002455589f901720e0c024882704ce191415c8019055a144c14b4019802a01fc45c4009968a004c624801505aa001c1c1808b0c8a01fc45c4007968a352400180a5154600746858cd101461d7c45e8e61009200546f28057119a19645558eb100322d140018aa3003a233455584a71d62196441380a51a16352402b8de50ebe22f400a80b91cc229d453b804914020234474854f0a2a001c00a83611651001e6e88311107e2ccc4498895189e347c04c884f161a23b40f380790e622ca4066809501420d947108ec3000e2ddc0044019954232f43c488eb001a2f046e8804300ea00cc59988ed03ce01e439880031546007400a8aab0f1237445508087001a082405c8c4f00da011404880191556129c68f80150172313c0438eb10cb235247308049019a0e7c050805b1c4201cc5bb86fb006e110c55380c5095e00d200cc03903290026004808480270b540018aa3002a004c00d87890031006e4668eb100262d140018aa3003a129c04a8ec3002a347c04588271a920b5468580491ba2005c01888bd00322a84006801b0e4629ec15380628037010c02780ab001e006c7308de51a92000c05484c10cb21c240248b3311da079c03c87310f5a0b544b3854f13ae16f45578523005611bc038401b80c2280c03d86fb007a0a2403983810c89006604685250a9d005e0018aa3003a129c00a808b171a00340e58aa1153a0232009caab1199000e00181111549000e00b8cbd13e22a8455287ab0d4635247308675142a012400a8209004a129c0148dd1122a196475888b514ee29d404580951a3e3b0c01184c101720e0403f8b29019a0e7c5c68e211bca000c3848d0b0176004c65e89f10006342c05d86591ba2352468f8023098237943848a15154a1a8c48a8eb1002a2a841048049153e14dc20086eb00a638dc01d802d07da1c8c007873111da2ddc71f89e1013e2a9c442801f117a1dec040880880273124162877b109e22f400f8013002a01fc1c080b9094e22d455080870256082455287ab0d460e1400c801b03121a4200cc043014202ac02a805b0112006407e8a6915a2237407840198142016c044806a8027333c00988ab0d6200bc5e0805d01f2008400c804101f600cc03b80f300b20b4405540219bca2ef45b1808f161a23b40104043954200544748a8b007a01ea016caa10256129c0318a9d029605da014c01506c222d45944025954a23345554017904e2a94351801712ca023200bcaa5116a1a8c0588aab0f5619d450a8015140227bc4b480170a6a129c02a804f00be02ac04581cb14d205945c6829b0ff61cf45a34017942a2a943518a0113de29ec2a78a15154a1a8c4f78969116a1eac33a804514d21d240a2847880172aac552800b094e0e8c3bb400b82222a92001c8b50006209c552801d15462e640214003803a35246678003117a005c62480250a92051c2e540039c6e002c0598e211a9219646f2806f00060bcc384807c802f00746678641014e1dea005c01d199e002c05384e11891000e0168029154a0074551896712ca011c00187eb0ee9000e0338e61154a005c4668eb10e6200b4014800316520d846e880b3155224e40378e3714ea007455186a3104e286471086591bca275c53b802f110a2a9c04f89e11c7e2ddc476800f00d229a446a86750099011e552801d0f562a8a016c06700062ca41b08dd100de38dc7308aa501662aa400b8a75003a2a8c35188271432388432c8de513de13fc2aa8a7713e63ac43988065110a2a9c04f89e11c7e2ddc476800f00d229a425f80470f561c4401640659546098c017c2cf01c2020a012c01d1546005c50c8aa50d46071c3d88537104e13fc29281ed005201943ba821d058e119c017802480df02cc7108003003e0d845944067813a2a92012c01d1546288455282c701662aa43ee868d0f6214dc50c8a7514021afc48e80670b4e01bc28780250be2107c3694065803a2a8c55287b10b7a12ca00bc00301720e7c552801d1546005c5cc882b008702cc552801d15461eac03240178006007455180bd0a6e017455287110f560e0405c839f0cea10b402182b1103e13b4534809b002d010e05a80b3155224e400183c901720e7c415801d154602f42968b39008602cc00e8aa50e222a8c3d58aa914d212fc04b89d90099010e05b8042817b2a9400e8aa30f56286c3518326816f000c05a80b9073e0a3c0688194816b04445524047954a007455187ab008d02ce45a8003019902c6509826c815f0b8432c8708812312e4294407b802a280c4fc86b280e329140424049916a2aa400a835d1651011e551867511cd)) (q (ReplayFast.packedGroup 2 0x20b44b2800100062a8c00e8015142623345e38aab140201ec2538aa1007a2b2c095800d032a012c4f18a8b002500164668b4516aa22d45558005002e3792002c007168a352400180a515460074685800505b61d7c45e82e1002a2aac3c48dd10bba002c7618aa1010e129c7588e6116aa29d453b88b50556) (ReplayFast.packedGroup 0 0x1262a940088111000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008800400a000008000002000000000000000088400000460000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008800400a000008000002000000000000000088400000460000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008800400a000008000002000000000000000088400000460000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 54, 58, 82, 87, 91, 157, 183, 205, 207, 218, 231, 235, 251] 0x80008800400a000008000002000000000000000088400000460000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
