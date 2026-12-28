import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642b819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c31847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10a177) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2644a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1161f7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0xb614c2581b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16224447889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xea1541a815)) (.fork (leaf 0x1422744c821) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39857) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622a453889) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de37c678c7)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x19226444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xba56d236)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc54839)) (.fork (leaf 0x1b61742d84b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1101e9)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c234466891)) (.fork (leaf 0xee1d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x19222424809)) (.fork (leaf 0x14227c4c821) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee19c31827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b45288d) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x10f1a5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x14227c4d897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb6565234)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21742d81d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12e25449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x15629c51883) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021f43d86d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631461883)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22e454889) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x6704e)) (.fork (leaf 0x1be27c4781f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbf57723a)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21642a819) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744680d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1021c436831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x103145) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b45588d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220430841) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xb4561234)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a224446889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822c456831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619c31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722a452889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x87)) (.fork (leaf 0x1be2fc4f897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2581b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10d18f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f821) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842e859) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c638a7)) (.fork (leaf 0x13224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb8569236)) (leaf 0x17a2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742a81d) (leaf 0x122894))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16626c49883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1b435863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x105163) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45588b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21642a819) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c436869) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e891) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x108139) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e434859) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b4558a5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14224446889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1151c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744d895) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c31843) (leaf 0x12581a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4748b1)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc3582f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x85)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c53867)) (.fork (leaf 0x3103205409812022443084) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 100] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61742d81b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e234466891)) (.fork (leaf 0xf61d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da394568a5)) (.fork (leaf 0x1da2c45688d) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d42a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a473867)) (.fork (leaf 0x18628c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11b806)) (leaf 0x3642e85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a625449883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1662ac51883) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846e8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x79072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822e45b839)) (.fork (leaf 0xbe1742d81b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x13e2444788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c434831) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x109145) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f899) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca35462845)) (.fork (leaf 0xde19c31847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c4e89b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c63857)) (.fork (leaf 0xea1cc2a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2b452825) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb5563234)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a228448889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x116a2b)) (.fork (leaf 0x10617b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc214427849) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11d80a)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2844f81f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb956b236)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3946686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da374688cd)) (.fork (leaf 0xde1b43584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1111f7)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x10a163) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b45588b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x640a813024043084)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11e88c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2744888d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c66891)) (.fork (leaf 0x108a0f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c31827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x104139) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b616c2984b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a224447889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635469853)) (.fork (leaf 0xf61dc39833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844e891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x398370680ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422744d895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe61ac33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a453889) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x10a16d) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5)) (.fork (leaf 0x1be27c4d897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c63867)) (.fork (leaf 0x1922a444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e23c4580f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c234466851)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d42a835) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1131a5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4b88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x18624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb6d66234)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d855) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16625449883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x16629c51883) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a631c61883)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x73066)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15626c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45b899)) (.fork (leaf 0xf617c2e85b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44680d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c434851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x107145) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca33462845)) (.fork (leaf 0xee1bc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc35863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb4d62234)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b616c2581b) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16228448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x104a07) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da394668c5)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x202304588a1)) (.fork (leaf 0xe619c31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc39857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22a452889) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5602c)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13623445883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1822e45a899)) (.fork (leaf 0x1b617c2d84b) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x11018f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844f821) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1161ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc778df)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x15224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xb8d6a236)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x107163) (leaf 0x12681c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e634c59873)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde19c2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a839)) (.fork (leaf 0xf21642a849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x102145) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f89d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1a433827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2c4568ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfe17c2d857) (leaf 0x123816))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21d439835) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x20220438861) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b616c2981b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16224446889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xee15c1b817)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19231c62889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1a2334648c5)) (.fork (leaf 0x1622b454831) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31823) (leaf 0x12589a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a452889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x10e189) (leaf 0x126645274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f22e45b839)) (.fork (leaf 0xf617c2d853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e234466851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c48821) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1121ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e2844f88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a473867)) (.fork (leaf 0x10ea1b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb7d68236)) (leaf 0x1141b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a625c49883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0d416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3d877) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be36c6b8d3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a324628c3)) (.fork (leaf 0x103163) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b4558a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2444688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e27c4888f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233464851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62744d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de344678c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb5d64234)) (leaf 0x1e62dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21742d855) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a22c448889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15629451883) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43d875) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1de39c678c7)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22c454889) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5b036)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14224447889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e899) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce33c63847)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842c851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x15229c52889) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x1be2844f81f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb9d6c236)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2d857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x112a23)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x138840))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a31461845)) (.fork (leaf 0xee1a433863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x108177) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x56c278828a86a7056c24e435184461cfc3bb8736869f07b4156434d855a2d54153433b87e60fbc10c433983922bb219bc8f5175e23e219ac90311fa086a199c4630663159c29b432f8ad214da196c53706570e741cd821486530e3c1c6821486473e647d44297852e376218fc2971bad0c7614b8dd486270a5c6e9430f852e3742121c24319dd0c2e1218cec860f090c6754305848633a2181c24319cd057e0af8ce085ff057c66f42fd82be337217dc15f19b50be60af8cd884a3094466142f784a2330217ac251197d0bce1288cbc85e3094465d42ef801632ca176c27318c10bae1398c5e85d309cc62e42e784e6316a172c24f187d096e12d8c2e85c7096c616426384c6308213ac263183d092660882750492300a170c27517fd0b7e572874e85bb2ba430b42d195c60c120a2cae30289028657380a0859b0e5c10a42cb8e261c5458042bf910a27ec4e342bb910a27ec45c42b184421924490863c853b37ac6f68299913e0c8c57842979b9a00046e7428f8ffe2004401880504360a36488891516010a2e0e28aec82c32b9c0ae8160850f2924576805915e109be042807e84b330dc0488c38813f198c04f8aee84a332dc1118cb882bf335466b815d95da05740af8aef0eba2bca125ccc51672331a123ccf119e609160ca8aec8487338c1158ce4820f32946518b3318f503ce0838c8e8017002c64f8c8f0482002c1388273193e03cc6288c6118e6002c139824f193e03cc6508c87191231ec6378c5f050e313a120cc65165e319a079cc8f188e2c94624400b851603cc1398c6304e231541378c4504b630d41228243048e092c128824100163e9c7d28bc48017002c5e9424184822f82128c25117d5092e1258bf8848f091c604424384863062122c259184d03ce1398271049e096c1318c7718f2319c6308c5118a631246208c2f18420a3412482451802300c5fe8bf101e62fba146cc110dc23032145c27304e2093c6458c8d18f609fc6398c6118a60a1e61f8c37163e30e213fcc7b18ca2cac633427584ea2fb410f8bee84eb09145f8427398ae089c62c4271849e09bc621424f84e209cc1278249048a304c60a8c0d1802300c5fe8bf101de2fba139c263184509c612d8c3084df09bc1318259184909be12d8c3284c7306c0018c1c84b730a41108c2a84b3090c1278c168487091c1218c06848f092c1238bf6849709441258be884a3094412c8fa51f462f0a12cc00b17a109461208bde849f090c1248c048487091c1218bf4848f092c1238be68497092c1278fa31f422f02127c00b179d092e1208bdc8493090c1228bf28487091c1218be4848f091c1248fa11f3e2efa124c00b1799091e1208bda848b090c5f18245048e3e747cd8bba848f002c5e4424584822f5a121c243048a3e7c7ce8bbc848b002c5e5424397b209065738bd480172b8c5e3400980122dec005423f80122de4005423d80122ddc005423b80122dd4005423980122db4005400780122d640054005800a2c44003422b800a2c3c0034227800a2c340034003800a2c2c003400180022c24001422380022c1c001422180022c14001421f80022c0c001421b95d22b9457e421995ce2b8c57d421795ca2ba457c421595c62b9c57b421380162b84004421195b6002a103cad700150806569800a83e32b4400541ef9592002a0e8cac70015070e532800a8377298400541b994be002a0daca5d0015069e4db800a834726d400541a19366002a0cec9b10015066e45b8006832f22d4003418f9166001a0c3c8b1000d0616456800682f721c4001417790d6002a0bac771000d05ce3b7800682e31db4003416f8ed6001a0b6c769000d05ae3b3800682d31d9400341678ec6001a0b2c761000d05663af800682a71cd4001414d8e5e000a0a5c675000d04f63378006827719b400341398cd6001a09bc667000d04d63328006826718dc00141318c6a000a097c633000504b63188002824f18bc00341238c5a001a090c62b000d047e3148006822f189c00341158c4a001a089c623000d043e31080068217187c00341098c3a001a07dc5f1000503d62f6800281e717ac00140ef8bd2000a076c0070bc60012075c0070bc20012074c0070bbe0012073c0070bba001206fc0070bb6001206dc0070bb2001206bc0030baa0002062c0030ba20002061c0030b9e000205fc0030b9a000205ec0030b96000205dc587001102e62c18008816f0cec00240b5866e0012059c335000902c61998004815f0cc400240ad86560012055c329000902a617d8000814f0bdc00040a385e6000203ec2e5001101ee0bb800480f305cc002407782e2001203ac16f000901ce0b6800480df05ac002406d82d20012035c167000901a60b2800480cf04cc000406582620002031c0bf0009018605e800480bf02ec002405d8172001202ac0b70009014e05a8004809702cc002404981620012020c0ad000900fe03e8000807b01ec000403980ee000201bc075000100d60378004806701b4002403180d20012017c063000900b603080048057017c0024029806e0002013c033000100960028029000d008e0028027000d00860028025000d007e0028023000d00760028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1fa204c22108110d3e15c834e8577001415d433386662bd22cbc3e516be0f9a2c9c3e916460f8a2c8c6c7170e1b322a0c967172625ba0d7c2a516860aa20d6caeb035a2cdc0d7453b95ea15045aa853a8183089c060453f8a7e2bd229bc53715e916262a08af4893b127457945878ff62bba2c2c7f715dd160e3fc8aee8b031fd4577457f800221d211dc23b14cd15f64f98af28af727b45794575847a2b322b9c9e915e515c64f88af28adf23cc578423f847e16d22b6c2270cf1028604f80a0866f0cdc578456b91f62bc22b1c8f515e1157e11587728abb088403f403b843e00ea0e5c1cb15d90cf6002833c893f127c57944a389462bca0bcc22b02f1143e11d850e838f071c57641b383662baa2adc1ad15d501c60018070835306a45754557835e2baa0d8c1b115d51556111873684bb0974577425f84be2bba1b0c36115e1153e3cb8aea8a7b1e7c57545398f322baa296c23f15a90da61b48af086bf0d7c578400980122b721a3c53915e90bd6110863c85d300242e14263947612f44e14047808e182c57540cb85ea032c6568ca30e163292120cc650d3a319a065c52d05d2323c12082e9191e14b40658263190231a417384e704b20b8c13a850705c22fec58a8bfc848331ec63f824104c5032e63280cb18cd06ae0d58aea86830d041a3821484e72bcc2ba8af302b609ca29ac83d0c9e1b2220bc41715d514ce30384168a632bb40a781d3039d141e2838c0e85d30ba464b44f389e63db2297c4f31ed514b61748c9884b3096461d44e789ce312a192caf1064a13ec246452b9e8e292c7a445299aee201c6bc45279aee20346bc45258c12232228ecdb305ae36c228dcd851b0e35dc6bc8d6b16ae358a28cce3d120a38fa28bc7f315dd129e19084a68a2703842d282ae839b0734576433186622bd2286c18b056e0aaa26dc4f70302136a285c7770efa085a16bc2d710ce2bba284c2bd05491306107820d04290d9633086f485df062c15242eb95d6050c16281aa85cb0d94578427f8efe1e0410b427389f61302138c21f0be9050e0a1874d15d5094651588ca849f2bbc3ac88010fed092e490891d042d090e1f883ed15fd057e71e837b1c7d03ce4b48bb312c9002e12585090486057c12d8cd304a20bac172800b049e09c41398cb3194632d4632827f01e6319c65286a3187103ce61f8c5301e6319c65286d1189103ce6308c4f18be31d464380f319350b961728c6f05de041c64142eb85de041c1758c87193a002c65a4509848e33f2125cd111a1e142467f824b1a01142612d8ccf05fe0c2c17bc24719f5096e17b850905d2327412d82eb1911142665882e9192e323c6578ca5166a328a174c25b190a320c13f8263849231aa12dc24905ca31c2124c2e90a12142c12d82630a0e0922285c259187914262738c4c8a0f141c60586151819141e5788aed181a016c60540079b7e001c6e045059bf200146fd45039d8e108476444f99e7e28f479e44f39ed212f47b344f19f1208fc7c542ed9f2200247c942eb85ca31d417684e704e23142172c2eb09e2096417244f189ce313a14ecded053a2bcc1938dea84af095c57744ed82a2074c0e644e995da075c026833889cf311c04f8c48839338dc7258e4d1c7a38fc7188b651c4d07164be85ff118501ae57681c500d60722271c227043113864be8607118513764c389831601136633d867d042d134678d84af1e39133e4e38bad13910e4e04b8218859b0e4c166426184c22bba262c53d15e91306190849c897f1e6c57544bd8a9e2bd2258c6f9026e12ae382821a894b2c8411a44a195d6060424dcaeb0282074c0d8423784ce050411b44998aa209ac1194495819a034410a449388de11b410a449189ba137c57f448d95e210841b4448b921e246410d41378df204dc37a448984d20862243c7230e4a2c02240c9fd13f227dc4fd821b0e3a1c7c580447f9e3627fc78e447d9456286223dc231163608d223cc2d908ef05f41a643c18ad20f0223acf6f0af23dc222fc45f12cd11ce4078809160111c659d81ca86c70d8c57844679a5a350a232cd7704da35e2230cb830dfd117e0bd88c288bb2bb40e78b3d0671116e4f68baf13e105c60b88aea88b31d0439b419b9ea208ec7a941398272066a1d0c2d30741115674683f51d1d0e66420839888a70e0429d444b870214f2220ce611ce910fe76a82391dad10967b98424886f118c29b443196d214fa214c7fd15dd109e57884f706c50ebe1d78f7c884b0ebc7bd442393f227dc58044219356114c578441d93de2bca20cc2a7169a0a8a20bc8410cfe1b1a206caed092e123c0e5440b90021ff20b5caeb0f3605ac3cc43d587aa2baa0b8c17102da1e5a1d5c3ab15d5102633d863c880b16941d443d582e605bc3cb43d18a9a07cc29e43cf8a9a14f20b1c50302c50f3657684f706710f060f98542875f3ddc11e8f78875705640b28796875325f434089a312d10e9e4be839e874b1bd45c686f687471dec50f40a58d0e1b1200dc01b01490e8610282a2839f073c576439f8d020e6e4cf8968873321541cbc1f905490e4647f890116010e3e3628b8d0d850a6614c8af28337066c10d438d91e62bc21c5c84106b10e1e11e858886ff0b64156436795d621043bd835686bb14ec57a435b90f6230a1acc97d0d1a1b121abcaeb0c0e28c43cc435595da)) (q (ReplayFast.packedGroup 6 0x34a236dcd77102235e213ace6d1d023a5a124c65b0a2d041e124810704e91b56001833a8da7386c71846d19a4e1e9c69446bf9e36283478e46bd9a4e076c69444019d1a100474746bb9df23c3a35bc81504351ad617b830a8d6735346aa46b1864215941f446af9aee20546bc41678b06059c28b46ad9462286227ec4fd15d91aae1a2833f042907de0fa81f70429158e3078562854f0af40be82a68d53376c4458ddc8d4b1ffc35246a797022322128caef100218c2095c88904a104966528ca3024a04ac10c46a5900a2c02351ce851d350206040855c8d0b0b6433ec193054505fe02b817e8cf7045408486f68ad72bc419a821b112215aa33cc885118d045e29c81170a7919de2858a188ceb3bf4339cf131e4d19c67a384fd1e9119be2d98503075e16d417b8425061519b608981230ded11e615e84788cd7200c10d466985b62bfa333c345067e1302332cd551ad5198e19a821b110a094225fc603118a18e40918b850d9505be4e1816f13950aa61518b410551049e30288c5024e12fa2fdc5fb04e1197651586579112047e461811f1195194e30187050d95194651586348c871c0c32b86fa8c832bd40fc863f8a9a0d1a31ec6071476230a31dc9890c0e193c42686c4856b0ad4167834c8c73048c08f86c68c6f1c0c32586c88c6b098430d45fd8bfa2bba069c56915dd033e06780d3042918ce4ba8981084518c63ac858683c708140f14099813e026437a462f944e2882316caf50ad20f42315c5ff04e118a604f809d0de9116e22d8af28c4f0b4c15746258ef21dd410b46238caa202c2c046018c0209c2310c22b0675187e34c883d0e06192c4be86c884471dd4111461d8c9a1c0c364440b95de1d64205461b9396272444287490435061e4e48187138518664b9897b0845185e43e857e8c1720ec3bd88328bfb195440185eb88522e642c141e381aa17aa0eec1dd03c60cea130c9fb13fa086a12fcaef04be2c9c130447195da11c419c44a79102129a0bfc04301a605fc01d43d187a22bd22fbc833040a17d642e8aee8413082c10482148be7074c0eb833a8be311ac23482148bdf06a459f81aa8bdb074c0eb82188bd70b4c15e817d055d17a61a4834b0429179e22a8e9a8b7739a473e45b19c8639622d7ce171c59141670b8e32861f0c3c28245ad9afa36422d5cd7d1b2d16a61818d668b3f35446b3459d9aa235b217cc2f91a85080e1018d1e8a3b341468f42fb84063462171cd051a310a7600385b11c89001e003851d1c5d001e14e82e305f6001c6f1429d853a3862171c50705c616bc6d4450789f216b46c944f989e616a46bf44f38606167c6b44303860616746a9430385f2141c6a242f984de0c0c697426f84060be468d42478442004c194826e84070bc41238d0680ff08840668085040601fa278cabf1579115e567861a861b115c18642838b560a0a124c2490b7509d61248c9304ea13e465542f184920bc42788c948337066c27945b7833616da2d9c5b30b6d179678b8f2c8bc73c6479545e19e2e3caa2efceef1e0517767778f008bb73acc18e45d99d123a822ebce8b1d3d17567448e9e8ba7398473b45d19cc639d22e7ce391c9d173671d8e4e8b9738ec72845c9860e388a14bcd9d052d171e6cf82968b8b35d46c445c39ae636222e0cd751b1516fe6a58d5c8017002c69d45bd801634e22ddcc9305e109262dd824918d916ee6348c8085db3e04176430b9efe0bb217fcf811f090bde7bf8f848197032c69142e181963482005c0cb0016349212dc2e11a11032e2dd82f706160bfc065825b19a116ee1708d0c8b730b8468542ed9f060bb21d7cf75075d13ce7b284f28b6f3d8c279452f9ec214ba2dacf5f0a5d066e79d819a8b673ce40cd44e79e6e139a281cf3509cd0c7e798831e863b3b1418e43139d860c4a21fcec1087e140c767443f887e3b722d8ce2b0a3b0a7470a43079bd20c1a182cde706090bf66f282fc8a0b378417d429d800e14742828ddf053a37ba282c5051bf914767038e08852f36bc14b42f39b5a0bca173cdab05cd0c3e6d382e2800f16bc18780071b4a14746da4007800e370a2d7cd8f0b5b35ec2d4cd650b3f353c2cecd410a0f34ac181cd1705f3091c68142f1995209d2123c4f9048e0c0c17c8cc9194e0bc2123c24719e913e664884f198d231f212ccbfd04b10c8e5fd825885db0c8c17684f11f1d0bb61768f9686470c8c27c84f11f1913e61768f948337066c7a784f91e89066e0cd8f5889cf139c7a684f91e85139e0cd8f56863f0c7c7a584f91e810c7e0cd8f54863b0c742818ed2863b10fc77043138626140c7684313887e3b7a183c30706260a746fb43138a0a3812183ce071c210c161828307053a37d2183c5051c050c167038e0e85fb0bf4182829d1be50c162828e0085fb381c70642fb85f60bf414e8df085fb14146ff42fb9c0e382a14bc29705f614746de42fb800e372a179c31f05e614746dd42f3800e3722173c31d05ce14746dc42e7800e371a171c31305c614746db42e3800e3712170c2e1060e032c66682fc85c3091c67c427584ea0c1417d82f3199509d61238cf684b30b9c273825905c609d41708506865b2bd42b2832c894f000444c8874894b0884041807e890f2bcc2b284a688b3099c0a084a5046d088e1118458890327dc4fc84870901166e11080850706) (q (ReplayFast.packedGroup 6 0x4ec36245df85720c660fc82ae83a3270c0e889c6859b004400b82cd063211141ef45dd8c6a098425e8b97153e271c15f888b043618841dd431d863a177a17ec31d0bb90b9e17382fc85c30b8469a40cb819634da2efc7910bbd10fe3c88efe860f10fc7498eac860b0c1435483071c4921561828e208f2b0c1470f443f887e1e52189ceb106251ef607188668a03140457642c98592215457545f78f7a1dec41d85f6908f037c42348838b4e0ae406a81930c4d21ee222842110f5070e0e18aee910319fc42c87070df1078e2d281e2848f003412340bf81ae02fa3f4cf1b1e3a13443f447718ee22bb2090c0d1024109261248aee894f2474253451d89f2147243fc2d710ba0d3243dc9790d0225aa3a9c75315dd21e6518818490ef222451588c290eb2bd4249834690e7180c464487191122a7c4a4486f88c62bca436ceaf062506460c8886b80ae00ea434ca310c0e230a433c0e50429218e0c2821a90970354082484784c21d244e248438e86155241fcaf50b4a1312226c1f9057208ca1a8c44d085902fe06280bf0f620d4241bc0d901ba0852417c8890c7916e62dc85dc90530dd44038afe904709bc17c84670d7a344a02dc05b15d90106020804904650b4644582d090433a5c40fc7951d5610fa0f5c26115e5017e69381eb1a51017602e80630465014e029805f046520763648b7d0d95206e3e287c3042d20664a08943138505ce0b9821a9027222c4e3480b953614b2403ce3d0fee38fa3fec8810afd0dd671f8e3d06ea1fee28c8af08ff338f45b28e3e86f30dd41bc8afe8fef24141bc8af089d72bfc27581d9067114fe57a834716d614fa069c65501a50bd634386450f660bd23fac74b145a270a3f9caeb0c0e215429c40b5816a086202ac22f00aa08d23d2caef1ac214a46b58d808ecf2bac30387668d1f140c33ac7910ce907260e4876089db13b457644898d1e1e92133c2670911150e2a685428cbf24a4496821685eb24b432f82f48a37361c28d8d611ad51fc61558b2905451fbe57882e516b60d8a3f6c6db0d5e086a3f4c4b315fd1f9e4be86070d8d1f5e4bc89668fab2bac15e855a8fa71e4477e47d18642164a3e7c09d07c51f3641f8a370a591f2e04f83e28f83023c3e047c991161efa25ac4b513fe2bca3e3c6a10d3e085a3e0c97f12ee0eda1f1c3e516b60f8a3dfc3bb163a0ed23ddc0af06e608623dac97f12cd00d65788aed00a213dc1b180350799127639980030431055e0ab849c8f5b226c2bf413f827e0b1411747a98d1a1e964be89668717181c1c5418f9196047c0c7821a8f472bd4102832e8f430df406a84450e491e7e228809d07bd12ae38184aa8f3b1be45c486fc8f3725f44b44745845e01d41194615816e086202dc05b0c2a2bc2131c87d04c50ec61d88b67076519be1c085db8a9a0eca295c985131a2c0212dc52b1a2a2bb45758d010d7a096c68e8d3086470c8c33745b98e8a176a18fc323063d10fe3a2843e89f314ac2dc430f8d520c3a17ec6a905f90966295825909f2365a182c6a90609172635485c885c314ac17047998a56096a101c2590a56080a065c52b0195001e29586a904b2001a2d4c52b04b216a2279c52b04b213ca14ec2590a561aa414e8e5885f7096429582fa8a0f14ac12c85068f2f096429584f91b210be6295825905f109be295825904dd0bc6295825905e1041e2958259020d0c0e2958259060635b22dfc00b0b7d16ce19185b283370c8c0cd45b7864616da273c32309cd140e19185028bbf3b8c2ef45dd9dc61772189c74506250c763a28eb506391e567718eea8f233b8c776478d831a064410a478b85562cc4156478388ca36123baca2514522c023b9c421133e266c578832107bd0c9e579821b04c2224c20e4299864e0a623b8c1c7168a073a1ffcd7704fa35e21fcc3f907fe2bfa3b7c2b9035d1db6652870b194509d6732845504e91dae0c9876985a60aaa3b3c84d0a711d9612c852b1a2a0be22fcc99912e109c630685f904e11d8e57682d302b607323b0ce291c9a1d7e718875d9c26386a3aace491c2616ba39cc3af0b6a109439c47538b022e7c28b424990ba1f14124474f946219da0e1c8030caa16120ddc1bb038615c23a6c0d5057216940d744b793fe12dc579473789ee14042deca2b14410c9624683250531002e29585bd0e9a344c338873700151d36170800a8ce31af467f452b998a050c66343238a562bcc3388aec84b3096430483228e8b3ae44c78eb68e733e1c176473784b6032a39ac6930cb60bd20c4caf3064213bc24e412183120482399ca0d1416086a398c43908762bfa397c193032a2862396c97f086a150223cc0c708f11cae04f866107c51ca6210899b07d11c9e18b83ef0b251c9621a842c8d2f1a4c34b821686a3085c3ad83508243010c01d410f821e048437b47238df6042c37a461b8436186c442819711951c8638286030ca61c7e5c286c68e3b1c1c3848b008e371c0c32a86fe8e33086c30784b08e2b1c0c32a86fa8e2723244658609147a06aa204c65b08110e3e4268607071d0616462818511851c06576805715da13ec0ad819105151bce33083a48127226410b408181260202378c70f0e1a2c0233cc3350cf2086a374c3350436221446546a78d4e232a371c371043119f6169867c8dc319541d246dd9e1e3c8a0f4cd2703d2) (ReplayFast.packedGroup 6 0x13f42de42cb859609824f6c2e308cd27ae0fe81ff042927a6024806307c5279e02388c293c31a1c3eb47358f661cd2204c7c5081120063ac89fd0e9220042af423184622cdc11949dd88ce355a4edc4670b3d27661be898786760e4a2d8c655130d16b62d685b093af391c4c28e6c859b0b343de43719c7a0dc471f47558eaa26124e6c88912012716130841c938324cc00287ec9283355c4a047398fa63d7439c49419ac21e946b58940937f3a04410439387d20f9418a8392937b3654173461587d2012c30a49b998f6323c3b685a88e733c4c79385030e7100c657581d7006206b2339c5590a8e1312283c507061d0c8e2f087d30ce60c8a289c2b703f2144a4dbc603118926d652485bc91fb39bc74084551d2d08f611e88ae90871d6c421473b8e761d5c47e49b392ee25c24d8c88914562a7c4e149af8b5e16c2427c84f0a5926b63d887b3042d26ae1698aee8a5f2634297416b95d6181c518816a93530384342432f872a0cba4d3c22704c1133626681f915e9268e16b87f0899b2bd426584cd0a9a14fa411cb99104514be41189968a270b642894425884211244cb440183da1daa0cdc19b0a5e10921fec40104323a341fe8e8e933b28ac51147559c52387471887549047039c0758822932f1c5438c4991844e17b20f3cf271e1e079c39c498d81be03a441144098c8e1022492c8871249261e07580e909561bfc5c18714926735dc13e8d7890472bcc130857d08b6224c3ac821a903b1d6422d463f95ea0e2431f46b5844e086a314c4210c5116d640e86cb0c1206aa280c68b0bfe1b12159c2b3059e0aaa212c3af084a1ad223ac5b508490726280847503910906499824110451d9649982410ec90c8e23a83228b6314042d84259848224cc12c45d38a02174a220c5010881080e12082028b53090449985a889e7090449984f285f7090417d4507848224cc2834797848224cc3cb42f9848224cc17c426f848209ba083c241020d119e4998466860724cc12083028b7f24cc2df400b9266002c6a58d5e875f11d41d7442588ea10924c2c5011cb9260e4998d48930324cc6a349758a02397a4b6c27f1445258e4c486090d89118623086fa92bf2bcc559889d0af9256657a858916a60d1a4aac67f09561b3a335c8010cd50a763468832800f24cc2808241000e16c428d829c8e7311d42db8738929311946b0473391ae089c3994943828627124a0cd831a9a167a49bca2d0ef6286249ac99f12d116ae2d582e68c1728b450f40b7897a22244e540b5816e01ec10c406190ba1ebc305403380c200cc05a47f9889e0ba228dce270ff238a223ac4750a362bcc7b78ab51ee111d623a8aee8a373dbc2bb8f7083bf35c428d41dd83ba077c12146cd8d922dfc36641238246232213ec27d04f208620c1c18315d924ce69e81fb1a7d1e0e5778d631ade1e0a498c43f0ce524be1be8af50b4a18b2495c7d31e25249e19d83b4924b27ec4e545ad8b5e0e0e2d6830e80ff026c1c1807e923f0f9c59383e892330b540c582bd018e168c157457f842e197c2bf491795e213dc1a1835e85e30904178449d9aae35ac24e444b8ad2112a48ac9771227092c2a049118f2a38d2484c9290afd1a3e436868e920f15a41c0854d06ba2dcc1e849019456272a178c76d05e123fe0c9862690cf1694433415795e617c4190815691fb1dfc2aa48fb883a2ec42b848f98286270a177c2b703f20bba2cbc3f3012a165a47bc2e71b02365247ac079043123ce0fc85a50ced23c61ef8b6707c122de13a881e85cf22dc173430f916e0c3a179c8b705e5171e45b85c6852f22dc14b4007916e001a14ec8b7053923be340897d12e123b63a484aa91d3292451048e785a60a8a472c5450a9222ba3d5c5a30f55094e34a818702ea086a126c253049a0a2a01fc039007e0f7a470c99b01e5012e1f4804b07bd19d615b86268ba3262430386c48393386c71b81c90b96397c2e88e710baa3a142dc8e9b0bc221b433a8322839338dc0e448df8cfe20f441946b39b0a146c29486b291af12d425b82188f571dac594867c8a7b349c3d58d28893b11946c04173896e127208bc11702e614f2469ce3d1c7e057c37148cf800a086a24ec4b50939233657782d504ba01b412b426b84d6099457f48c1832a0e8245fce3d091638fa45cc50b04fe2bac57682b7035d1a7e34f827e86a72bcc27d835286ab2bb4169819306a922de6d182c91b41032e0658d151a39140672a83851ca513f628084fd0d132bc45248af28c571a2431542b18d0e0ac238bc74b1112270a388c7110e2e086a45ac90506e22bc2459caeb008e0b140d947b5918e2dfc46545f5886a1ed220cc2d7055e10640f685f491631984391435395e6159c1a94695938a2eac4e446918d221a5410b48af83b2075457f40c18432099c046805380a6017402080c0915b28845ce8a169157169c0c982ae9153340428e8aeb1a6234cc35e8d1305c51f5e12587d680132ac4004462783da189a453c85d0cfe1bea452c2d705a6160a451c2b9092a0a92450c29906bd227e04886cc91230a1c145488d811e08ba309c6130c220d8a433c2b901aa0a92431c87d0c791e46310886283cf3c8c27341df83be079c19d46a995d60adc25043b987722c841dd4677854a2cb415545c5945a19da2e0c5c50b8235dc6bc8d6f1ac62d5c6b046218d8e)))) (q (q (ReplayFast.packedGroup 6 0x20dc3424a5190ba29445364adb811a08c256ccaef0d4a1ebc2f546ad8ef61ab222cca49115907b60f682b708b1256625e8958911b0ae42a681f911192b5e0fc854d0e891eb643e87ac95ab25f4390436d91160ed2186c091011e0e2a0a4c14505a20c340a4426b86da09aa538c3ef062a1ca22adca710431040e162888c82030404081855a95a7050c3a581b08c2b2bbc42e875280df01bc30a479f8ad21e7a568c889121b28ac461490b95ea15942f8853a851f2434485828e959f023402e83bc959b05f45764477857a11da565c78d10d51ace6aa87831ae21aca305c2450c1523ee34088fa9593085c34b860086070c8402542e785e213e468e87351aae0c0c1738258819310d40644ac7945a286250fcaeb03ae011450f4ac584c20b2c30786f892ab039c30189548aaf155c5754a859c262a124a4c4630b7907a644c861683c3349c6948aed03d20782279caf1149213ca320c33b0f7d15be0eb805108e113ce578889d134a15ba233caf50b46190212cc2f109f2347439a82e308ce26046a684f304b225242d549f18ffa085a486c6a5121a0a3a323c69913e1174632385d09143108445046e380aa0dec37140ad86c602b41af48e38532238c1af427b85ae09ea4f8c85d13e1018634c8060813302642cd4ac38136056a560c4410ba929ae0a7821886e7099c1b9826a8cd31b4429e821a86e30b3c334415f93e629ac1b8815f12660e0a55fca8314b120be4c4882e8e2f2a7c51d8716957b1be409b82ca80a7099c029821883c3078410c4ab9896612bc57f407780ee08b2482c99b0d3225921b5c35f06d62414353427b82ba0a2a13bc27b04ee086255bc2bf04352ad62c0858517462bba558c1ff09490b963a389fd138d022605580af05c9014e044805284e309c410b41298ac22bfa038c12900e10626579856503110b2e4fb89f905951fe62b087f8955f016c02c86f494d32a7c534415b95de159c0ad8256891b02ac057848c86cb21741b24aa98b46031c554415795e615940ab4aad815602bc1b04aab8c0e28c4461442d888a10b2554c19305b2177a4b6ca2b12d92a9e34c8934954b3604179427d9022233c13e4aa3900e27ca20ec57d1732107252dc79514b52a864128a16952b180c38286c68bd717ac5774a9390ba265a548c6030d8d2a3e72585d2861f31ec64789b90eda0c3a546c6830b610c3e1c18529061d2a2e18785a90a520e0a49cc93d127223e2153c0d5054d2a2616c8c8e950f22244614a8595e2389c28c89ae9507234c11388be950326242ff88c285ff07dc45142ed85fe0bb253fc83d053929f62608a5e94f70d2421584c1115529e632d86f4929b0a644a683e886273a5c1894a5f818e297a53bc3810c8129d63de83a091fb28cc4fb89ca907323f4189435190721b22064c0c906a129ce42a8e3494e301140d64a35946a22fa0d0c1a10de929be2118b011466271a536c9a10011290e17e8a428903294c24043c18a9a0e041e04a6b9c3a384c2d74a69842e299e3a189c294cb062c1778b2d1495286e25e853e93df07e41e744cd899a27ba39ec4c1057a0aba2aac73d0aa90c2e25e834685ef0bdc185482395e6208c50d4a438626290a51fc1f9056e20dc51f43cf87020f3a44ac99b11291e963d289bc8e2332943888ca294c718fc5b88a0894c32dc41a34a5f857a05f451f4a5d820e0b8a52dce3514b3392c48c498b872a262a504c389079d1da60be876893c31534047823291bf1ebc46f498b8aca14da4c2c17d1495144e0be85129307384c2d749819a9a35542ce8a0892eb3a1c74d45af8a0a27cc4c285191c5216ba187cd4d09e60e0c4a4830e82e73c6c0b98f1c82af004c007815690cf02f44f0473b8f6e1cea2e3c1f910cd0c162e38304852f0a5c18245c98b8e17221d7c2970b910bfe1d782fe85ef0ebc17b45d392ea174a4a0c9751ce524664ba8e7085c30b844c140cb8196260a179cd9b05e5241e69989808af315dc5798ab50af22bba339c67315e9114e2298af49107081448c4847920e2bd205bca3d016d112e2258af48f8703a4423464983da220a091c9210c91045608a812284471f0c3ad8222828b050c0a242dd80b60b7216fc14305bd0b9e1738940816b018c05a44818902098432686cc9017217439147979316202a33ac17d0ce90c3e3cb830e94a7211441c842293e31ebc419449d9b0216aa173c9f10939096612c82e6949f28ac44489c291f7266c4b548958cc22bcc55987150df61c8c13088fb0afa1d6444a84aa949b2bbc3a986f50eb603ec10b4a4b856e07e41554a45933626ca521cf0515e63bc423f8322863f119c2ce419b8fa63be47898f0f1e4e3c8c281831f0335155e0d88b130aad096e12d8980915322a44c049859c922612514ca2b144127c65148d808b27164c1f4872b08420e92092cca5194627c409249e1818a278251fc2d9055d09462fe8251043528e65c4824e946b08ac4694a2f8e3a1b32514c5291ac5287e0d981431385090663d8d0115d6323c3b68240943b2bcc4fd88930af9286e07680e701d60c9a508c43f1e25210e3d8884293db34045758aed1a2a1af44f64509892a1422507c0d50a11283671889f2941325042328d80940f25dc4b34a0384f205e2500cd9905e527d678d88d71e391cd6698898088a7153422946498c921cd24f9ce47130927c6115871093df) (ReplayFast.packedGroup 6 0x97c04b88f484af0a4c14584fd053e1a6c14d88ef08922bd45a780e101c603942f889fb0af605740e68aed165e29245788395005a1bd404f825707c61fac14e402d851613f41498af514922bc43fc8a470d360a6c2248b4f01c2038c07285f1072a0a7c14485110ab215a45778b3b10ba1c5420b800513f615ec0ae8b41005a22043ce8709084a221c2ba81431286133c54b87748aeb2ce42ba8590884b073400280e715da1b944c78afd084a2baa372c4ff16722b7c58145918eea23b227fca2b0bb910964428aaa882f217427e80e1053e0a4c34d84ab09622c940338b2e85171a6c149844915ea2d3c07080e301ca17c406a8aed09260e5414f857d0ae627f44fd815d09560a2c28885590ac215a4577885d0a5e2d4c453879d15e204243f58a050b220a74212898f15fa105a212c3b71542227a145cb4f0892038c57a80e50be215f44fe89fb095615cc0ae869b05260a6c47780e115da124c1ca829f107e1be402d81cf0516285c04f86e504ae109429783e515e213fc5ab4a178d3627f44fd84ab01c21bec4158a16853b17cc575884105392d5e2a481dc8b2312ac550859096a71c545a8c26108392d3e2bc82a113dd2d3625e844a874728b41d1421384261c3416542cd81c223bc14d869b0df21bf4033809f05992c96578829f05261a6c07180e1088a1aac592879c9697028c03284948df31be437e809f0e0d150e2b28542886f10dc57a4b4995ea15942184a7794ee2bd2224c4490d361e6a5a3cb3b15e509562bc815d04aa09220a7c14f03a62812224c2a1053618fa0d8c60f089101d603a807903612c7641e8b1c968b21f45364b4390820a7229cc53915d50a763bd829c96832cbc2be4b3d85ea09fc53f48ef91de0a8414d8af50a9a14fa59dc7590eaf2bcc4fe857a8acf2bd42b384308aab1d5c2aa47a783b61e9c5754b3980aa23d411a4b07910a086a4b1c0670515126e5838890816f00940108aeb093605042f68963012219343a28261016d1e5e529879708452cde2838754805b13f40164b3584fe16aa599caf11c52234c2e749958e12265437d4b2f80b613f41454b2d93962e5c4e34b2b92d22edc4b345ab945628622d4c5a908ca16aa594c77f108523be477869b13361e6a477c99b15ea2ca43bf87810cbe23ba594c0e301ca124c5158a18964f28f431a48ed953e249447684ce964b016c053471d8e061c1438e8a990ca1224627e889082b717c401c815a96471af412c4b219492285a4ecc44513b12c7e47a825e815302a4014821486b726241ad4b1d8c961b3258dcaeb0c4a1d9e51d874b0ecd255e518895696332bd4150829b0aca0e0429b4b1783ba28fa58acaed03ae1cfa29cc6070a71258e4b181b2884b11142128af08c632bbc408863095bb13f452487ee8117022c56e47d5843217b402287d495872b0c57742c185820aba586caed0be62812532c8d71201121e57984ef08c6121a50ec5a314c910de2b28436826f1a644cf8136934710a458685808c2b18544d18752940b2bb40e68b19039d255e3bd8a188d6b1b4435a81e08e9b07e43a647f98b321fe220ec41d15e5225e10b88970afd20165798a49143915d654f880512ae28142ba4b1392f625cc35249278e8a249a56bc08f15ad240e00285ec89cb139427a8afe8893240c19b434b85b20e042d1844906961c9257bcf0513aa3c1a2b1caf11206158a565c977150d2aee0c184fd0add25661c485a112b1061e3a58a2d030d2a6e24b828a93572bb40ae875913560a2a3bcc37d0e4918063bc860094c32bd453084c4946f03dc63d48c98c122322422c5790aca15ca18cc2b7063114b64c48a9b146e211429640c98712032253dc6450d9929b657b88ca888f111c17441298ab204a21c9c569072529ae23286af15dd2916164883d05490b861708d2701961e646808cff169234a22bbcaf30aee2aea51fca6b15d90d2e1a58a7a8e2705f451f42f98d4e1c4a173c2f905cd25560088aca9237037c4aa4127824e2baa0afc15f15e118ae48d8a448b1f035c2c740bd817a18aa2b7c56f15d9298e4308a6c9413282457a4a5594c62bd24f7c9ef15e90f3e1e78af49317262c57a48df90ba237a471c4fd14a910c657a84310a6d20561ce820f019a02021a2c42111c505fe1a2817e84fb205413e4b11803e00640f0499d804a00840f0476395da05f43b1491f8f0209fc3bf824b0ff91c1e16b885d04ad1b2634c861f15aa19421a8c70706a118be520862e8b6b1b2416485b486d329244ce403d8676247a017c369005e0d7a01bc037007a08c2587ce8513e6290a2f7c5ef15d5290e7788a42961b07ec2bc853696172a5c54d8b00814f0d7c14580a700ce1ef2584c261138d2c1e05380670429290e73c85e704ea290a47ac1cd005a23d2582ca3b057e1f9c17284aa80a715340f9808f07660edc3a280b100a52c0e039821883cf3bc40f347db8fb61f64366458f95d6142c518858e95fb10cc21788ae95f7222c1d941e79df22bcc782847f03cd1cfe028833889d32bb416c84e88b1f1cfc3b3423f8b1e08fa57cc2d700b60ce2331c335136e198a57bcb7f118d18ae13f862a8917086c24589b695d3181c42986c695cf192c2b64ae58a9a0e241d94a6b88e207340288a6a95c72924456402d839a00b41454ae18d32267c079427b84f62cfc0e34adf811a2b761f983b68d0b)) (q (ReplayFast.packedGroup 6 0x86408e804f023108d610a834100862552108c36f04d507de0fb84a483cf05f41bf416d8f261e1c50c414f8d66280209dcaed02fa053a06eca2b10fa230a06ccb5115e502de2628b7306b9028644588c880eb2bac0a08075046900fe129816d160e272a014c029054229da01ac4bd0a7d00a6576813b1a021e64065800b15d61af43728f5d15ea00a4579847f1e0a3bc4016842111de39e414f829b05120a4c34d80a109ee11b42378495106e1ef463d8c8f04823a8c3b6897d05e2267c4548e291ab6355c2e081df016e35344c082f3060a134c26186a90702345401a842507fa21542e58e350ec2174c2ea85b90bc2036428885691ac203743de8495091228ac0168993134225f434d803f10ce247449d896d06a2290458540dd9cca24647428e9b10da1f4c78981e7103e09d43aa8507138224cc329848d0122249a06cc29b05420f3a05bcaf5014211b423784950dca21740148af305360a8434d87af15ea0e043648b4d145616443648ad5097a09442bc84c48143384c0148af3136a28ac797813b1a021e64065800b15d61b947ae8af511de0a7c14d8289005a0a4c150869b144213f4108825b1ab6170406c8c8f020e27b46ab81df0b9203744c082f30f2a028444481c901aa2624536865d033a10ac4b0852d0b5610242408825123e273426780b7064a12f40a186e28393281c490891d166903de585894706a102867148e350b96353468a8b150d7a2bcc23f8f051de2108473c8e6508aa0e0414e854d0882358405085d501ee15344468b4b0f7d03de63d876d04b207243b08ea3123210542158e85077612345218933166d037609d802915e628ac5108293053e1b9457584fd162a0a8406e80d50b561e0457a8b29122a0e0451587af10ba03c407b897d06b2180c27f862d0bf90d66461888b0cdd0a760a7825c81bb0a4c14f802915e604ec57584fd162a1b9406e8b7f107a1ebc515869b10ba0e2c53f897d06b2117c30040dd827600a45798aeb05260a7c477883d1456164427e8b1515ea00b421082a10d362a5431b821b045609742ba40d989fa037406c849b05391806322827e87172bd41c0869b082a187c56a84fe8277255c51d86e500522bcc57a829b051200b4150869b08da11bc24a838b108225f4303885d01222a543f3862104c21b6430086310f5e04ea318c84713de15342bc8233045e050c4e382bf10fa12ac40d86308dd3050c15f46e595ea0e04150862d15dd09762b486e480932bbc04b804904b91b961c089868afb053c576432d8afa086201fc88913962494016869b092a00fc4c989a114a5028658a8b0d067601b403482348037006c050403f9312222430e8a9502de086a014c02905360a84008c01700222bd4234832c805323bc190802d08422bb427d8af50aca00fc014846b163100a62108215133e009e01480268b9b074c0a08a028b97172c2e6851b1c691b6e33585ea8d6b264c56c46af91162432180c3010b250b8e17882e28d1325f436d86af0c45189634689990f35046e08d80950231188e19a89b70dd1164e012801f0c81164644289fb165915f605580b107d1157668e873483e31a4453c821683df090c3df41a383e2068c0f78b00891f02142ae444792460e542a043df862e0c543444387840a1da2197caff070e27fc55c8af284132bd42d08209065d0e8e303887882af2bcc27d815680c72bac518806286fb35bc6c2435f95ea15941c0853a86571a0c2448bb70f3502a657883210aca00fc05442cd95ea07e45988a5482d72bd41c0890a824f2bc471385191419018e4be860702d6049c3c840498092018c1f240a988d617c40548027804e0d7a0b1c749064d056e1a185bc809714f435a403d86fa00f2016c02d15ea0a8434d8a7708de11b43de879a805b2bd41c0802d09fa16f2016c04b0d3600b43cd404b854229da016c15b0afa0a8414d869b01c2058c070857d15ea2bb4016829911de0a8414f82930d3614442a48447083e0fa402583df07de077404f833900b61bd4415885d16422bbc51f8af082c71314225857915de217419588ef15e2111442e857d15da00b414c869b08560d7c0178aaf013e196c1f3833b04560b34447827f0b5505860b181608657292429742cd8d36038442e8715053e0a4c255871909622c9402d896282b72bd42be8aed005a0a6447782a1053e0a6c14989e30aca056c57a84631691056e5a482cd08d6123c24b805b004e0734195815b10ba164c1d185f315d515f6150829b0af900b601682a1053615f65798af50aca0f3a09dc83d0e960e2c51d8b050c8a21f409d82168aeb2bbc42e87af13de15562bc82508893399473c8e130a32386c7258e3112322c3a212cd1515da2bac6808b22882f12ac58e42cd891e2a6a09dc97d0716189442085330e8204ec2aa8a95156d0a765768af108a201641af896301510a2e27e848f0af9097e0ae84970af500b6016869b0f35095e3118aee82b317cc1f140a7813e025c4538aee805b2d3c57a8449053e0a4c07280e30be20a2c27e8a4915e21114016825702b205740338757015212ac053805b0599056612b829b15ea0e54016883f097a0a2c5248af1052611245a780e301ca17c414f8b2f059a1c1438184ab04c21d5c0ac869484af00b414584fd05260a6c2248af5169e038c07285f1053e00144fd857b02ba095c42e870715de) (q (ReplayFast.packedGroup 6 0x16c3a5886110b221742fb8aef0ad20d545798a2d0d86061c4e481170c6600b431b40ab926e2baa03dc07b15d5025632f85f880f71d2c29c403b953e299c125400b80161a344bc86d710ba1bb429a8aef15ea25e434681e312d1002e005838115e9002e41e868d00f6263c0e7843508661054209842f0822103c0558b3f03aa076416b805b00162bd409486d710ba1b1c57780ef0c1200ec05b848114561e1a005cd1500161af403d81cf086a31ec27c8d1d0e6a15d42e0883d0d1a263c7098433082a104c2178411081e02ac2f98b3f03aa07640e981d708aa399402d8e7915ea3d7409483e507d2025418b85ed0dae1f3204ac6ef0eda1b5c42e86ed0a66323c17d86c715de358c3c180951a02277430489d9013617242f68707137209646b5803b15e2389c2e7831105e608542208911001e17547978448816f2bd417488e5016e0a7a0e7c68d0dda1e6a085cb2b12d21084475898715e102ae16b805b015605f419c84fd0b7902ae03d810b107a1a344c78435082a104402d82d7079a2bc40c0845d067213f43b8815d01562174577410b80f61a3402d82d7079a2bc44c7839a81572bd4085805b0dae1b1c36680ab0c1212f44ac803b016f02dc249410b82162a420b1c2f50c2d02be57a856508c61622044c7490d2901ee57a854d107a1a3403d85f3076e024436b808f0d9901ee2a6807b09fa02242de40ab95e6192c13081630d29022616b805b02fa073c0ae845d00f613f43cf860712fa042430483cd09ea2bc410580ab10ae217c2b9808915320e440578a3d035902be536888b13760ecc22d8579043a1222044c83d011202443f18143044a06ca044caf3107a0ec41db888b07e20fb404481ad0fc612440a182c281572bbc0be81ad097212ec1e040898c961f0c193407b82fa1a3416b883d00b60ce4044854d00f502262a68a2b0be6016c1db83bb0faa222c2f68a6d0b7a02bc05588db0fde0d8420d84210f3501ee41e868d05ae016c0be83390be607f44be83b70776222c3ea85ed00f6089410e822905f2236c4688845091101ee5788aad0112108403d47d58122022c36b86cc8ae715cc57947cd8dda02522b9c7e50cd6224c2b9479f95ea20f43cf897d121a222c33743cd83020f323d6c1f3108d1e7e4be868d01221b5c3674795815602c41f0479392fe10d44b7475f88c627122e9c75f0ba51e4623288f68bb7023c2ed47878efe28622a2c83d14f514ee2ac85450a751dd61ef8d4d0d651d9657a89eb14a9185e10b865f1136185a1f0c3e116d60f9a160c58d05811d8625e835e8e3f169436c45f992fa17e2251c109118d0a8e16b885d0545127e579849f16e2128a03dc34312d101de03d80768e3328ec54e897b109d002652380088e1712f4530419983322bb2258c67f09611c2630481ac86071594181470791a61fea382ca8f0a3616a2134c26915b51be652c85d30a37146c71842a5859220ec152435b86b6085a29ccaeb147614e20a4c219008a0522372c8dd11951b8e12281ca85e30bc44838d1505c51b6607082d9054501c62f6807104310416082867f0e161182361c4bd09890fbe1f78aec8d530cec1db469b863e23dc2c7869188ca180a035caed00b20b640354679991e1db417d46418e6a19c4083403d888a007c18a803c87df0fcc1f78b168c63276c338851c87f7075c0e989d887ef17b41fb83fb115d09ae57a856508a5099e135837704cd0dce500804e84d709ac1b941cd911225dc465404d95da073419c8151009a0cea310c999125a2592301cd6113b51806303897d118916fe6b58aa4820f041c4838d1514b90b1e28889dd058e33fa0a7c5bf029d0a5e2a185530b820f7c14b429d853a2bb2101c3fd0405174e72689188b9739344a045a99c9a174a2d3ce4b1281167e42a8e368b3b1e542e542f39b060bca2c7cd8313790b861708d588aeb0b846ad400b85c2002a065c0cb1ab1154e0658d5a8a87032c005452d8eca167228ec7650b3d14463b28d5685e30bc428e44f985e213e2083c1070a3913fe3d78b3c85cf05f43ea425985ce16a2053c34304b1025604a80a6894b1a343cd420b953a1f3205bcaf50ad2082c1ce80b689370b5c04f81110dfd122605b8af4817b030c05e40c5818a163a240c99b0cbe25c2016c2b90b4623fc016802915e1117e32f8904881324a43d6414f8b82053a14bca01052d053e0a7829687fb041c27c402d83260ae42d18627133e00b21efcaef1ac214a41be439785c235340058d590b810e2e15b839686df29242de428792fa1a34595427b850e13f457681c7167e22420fecaed05ae057413d413f811e15340fe813e86b315844574135826a04f42c142c3858606ca174c4f505d1084e348880a82eb084c211416982d205d421443538702190208ac603022a1b0a192c6070c410b5657787af10ba17f2163c6bd15d90a864be8532853f2bd41ca85a10b110a6e34e868d0545082657a8395107d003e00b800f00262bd4249820885272bcc18d835282d72bd42a6816a847727dc11d4289947619e211fc553058e10cc11f4275805210b204ec4630b46027211bc2c5046d06264378188813b07e404e42598b4e1e82129c71f0d9509065208a271445047619d821907be0fa208cc81104da2bba04ec3810a85013e2e58e130f2901260638aef05aa08143cf809d0ad2114418a88cd0092) (ReplayFast.packedGroup 6 0x5ec40081770f3a0d2c4b44089864e012454f8381172e12f4236846f092a082c34c819316e6066405b823505aa003410782470e7a29f43618099013e126c1e489a103420b2c3df8a331025020606c885d15d601241938af516e62bcc0cc808915d6036415e832700922bd4236846f092a217434c87af03262dcc5798199016e08d416a800d04420e74107808114fa07c40ab8835104a210c2fd821710fa28ac5118901023e291c30c415795e60884105885d0f5e20cc50a827f14c621f412388fd02ad0226578899f03620cdc044813785aa220c09b408984c2022419a41f184c218d434a8b2717562b4c481829e81b30c9c0248af504162bac5b98af303320fe41fb8a9908222bd41fb8b97097a2bac1fc869915aa187c02484f7064e2bd45798261070221743d78b73033211b42698a2b017a2ca453f83e5138e0be450a887d098203641a281f088232bc44cf8a51066e22041c8434580ae0d121fbc61f15e61a641fb43f9864e0124236846f16e61c4a1fbc97d145612fc328432794ee01242d18af48583087c3088099042909ce346877b00c5046e2288059023508f64bf84350735076e7098af11c4e146452d412982521e92093ce1b024d05ee45d88bd165905660ed880082af027c0d0413b82ae2bcc577827305a60814234870115860852024c9570091042644587f481371b4429e832680932bac0be810905a62bd42b483f902760124579827309f61c042f8856f013608ea024caf502120fe41c0856905a62bac09d817b02b201240be80b70b32081401482c103c61a642d585bd1456082c39b83f70c5e20ac523829d04761084221809f12d22abc39186fb087a0ce42ee823d0de105660848aeb15ea0fe40be869905a604ec42e83810ad22bac39b83f702b20a7411d805b0c510d564c9897312d1093633f80e906a905ee30f84110b55042e73c84488213042c57a810915e615944f7410b95d60424579817d15ea15941fc832109f6169414a8381162a13b419d83a907d104260bd845d07f22bd42de85ab0c5e291c0858781041628ac34c8aef16522bac42e817f0f420cfc3338a7d049a04240d0865b04fe21f4596811f12b62af20bdcaf50b4a16f42d5862f0217291c1058a2b15de21743d784a50f52264c3528ad90cb609fc0bd810b1659117616a8aef10ba1ebc53f84118cfe1b2451585bd12fa1c841058b970c5e291c130871d138e1514208440b81b60fec45f8a3504a2102c1f985790f9511262f3841b1d0910be73c84550ba9106e2d3851b0b95104e6b08aef0eaa1db4545441190fa09fa1fccaf1136a2bd4579856507f216944f743f9874e2bc204bc09707e60f8a1fbc7370add068656c81a10dfd0e4e1c983f907ed103e6bc81191aed008e01280230e0d036e06d80df117d0fee07580ed117d0f0600c801d0e0d0c9e46781e08647048c253821685d3384c4c185050b95082e4bd820a84770e0419d83e2842721b47ae832282272904512823a821304240898a5f05d2231443e895b042e196c109424d870228ac17c415988e209340ac431195e629244af42f995de0b543d7885d064d0ba608984a285131bc437d4199801615944f7410b939e274c2c340ef849626ca05bc2d3057a00a410282ae8017002c57a409380b605740e5400b81de02dc579800b0c22183c16a82610125033e21a80cf068610b2049caef0f5e2bcc5248b29083a0ba404940fb8c0e0a22077c7ad016e26d457940b78cfe0be41c08af1016e2bcc3dc81fb0f5e2bbc2b48489078220f407d84bd09ee1edc02d8a2b0b220bd425580ef08e215bc1fd81d30752261a07dc199030201ea05bc2f90f6e1ee43d78aef15e22bcc05b817d0b7a13f402d847103a615bc2b4838112fa03ec1fd810a85f31a3418885a305f10a7e10d8251053e1f0a193c6350b22155436142f9864e2bbc188897d00162bcc41e805b14fe2854509859105aa0be45788445014e245c54a840e85f3129457786e705f217aa207c29901b10c9e578831115e615a40c98381040a00a416982af016e1b0c15e86c886230c442d28af115e6002c14384a512fa29fc0ca832712ae2bac210805b081e16f2193c5bd041618bc523841086232bc4579800b107a0c44322832715de25f451585910cb6246c36d42f985f219aa193c0290cea02da188caf315e2002c2de8a47016e05f45158413064e111402d897d14fe103c105827f15de21f41888a6d051e17ac32a826116590fee2b483fb08e10c9e579800b064d105e0488a2e88272bc4579800b00b60a1c252897d12ae29fc2108aeb032a18bc2de820b148e103c208c6e70d69103e1c0856905a62aec298898687cb081422543cd9a3a19021e0caeb16361d2c13143bb905a28621aac0eb082d03ee07d85aa864f096453f80fb81f6185a188c11310e50be608989b685eb037c074863485d32bcc411866b0cb617aa161ca8906310a7e2bc86c284b31edc3bf8a7e81df25f430b80ef0c1a1b3c3ee864b0ca1002e00587af04b22bbc0fd884684b3002c4138a2b143108a61a184da844b27cc2e5421d911229a20fec4bd0c69073e59684bd15f5063e4be8480830f28ac50c414b94e6174a055ce1b015504a602589dc822f277418f40b795d61d2c1b340ab8b3e1be2016c14b031d002e57a800b005a168c49b8aea805b002c055883d00162bac346877b0702))))) (q (q (q (ReplayFast.packedGroup 6 0x16947518f2f0b1a16645aa8aef001211c46b08529042202fc1c084551cca36341b28591080e1c64201877d1cf2068c3a58aef097a098c4e48697135a085c4fc89d3139e0d5432d83e50a2d068e1af835d1e0a15e47098207075e09c438c807f148228b43a58aef001219540e189ad10fa1fd44e381d10fba274c37885810ada216c1f281a3034e1a9a0e1caef0caa0e040e188a502ba274c502828f165909c6334855d0aa60f7c500859d122211042ea85b90bc2082c17681f10a063c9c495886d0d46296414482710fbe0bd2147c1dd0f910a2670988bf14b224441d38e2884e32bbc45f8a390815002643289a1001102de57780b70bd5083638c8a2d15de291c4e789d303860984302820d0cb616143ff828f0c322312103c28f0d4a0d544b9869710fa1a9a0e3c1930c15070603f8af114ee168c57140c393f227dc1448ac4816f0ae443f407f80fe1d2c4d8407f95e6126c23584a301860b4c03f8701016d030e0408af30aca07e41c081b5094613ec24d8a2d0e9611ac23484950186120c0e08af30936120c040856503f20e040da84a3064213ec2318a2d0e9611ac2348495097a1c2c104859904e2071c579849b08c611ac23484a30aca07e41c081b509061c2c2cc84fb145a07741038081092a12b4121872f0569081e19d80510dc628620e3c7bf1116271c25984b7095e1cbc15a8ab90e62110c04588d70f7601441b041c193921fd425984b7095e222c0e083ed06760dc402887f903ba071a0e0c7bf0a2a0ae40d740c381022bcc2b281f9070206d4251832109f6126c5168e6508e2363424f81510e5e030c3fa888b03822bcc24d8463145a128c45688dd0c01070610382d9191e34541e68553052e0f7c500804f08820d3457984a309f60c8424f808103f2126c2b28381036a05442318469145a1cbc3fa888b040e070416d846b092a0ad47978ef11cca3c1c19d824306ee0d842228326869b15343df4271864228b41c0856514321cbc3be8777056a09c427d81dd04861b8c256834c84e31efc44589c704e22ae422183e8869b014419d420789f60e043f887f9097214543df41b58b1a152426240c381022bcc24d846b08d212542318a2d094613ec190849f0e5e0ad40a8815d15de1d2c7978ef1070239940fc85651e0e11c46c684bd15321c2c10485990b1a0d3416b82d90382323c68a83cd0aa60a5c1ef8a0101862bcc251849b08c622b446e8a2d0c01030e0278441064e1efc395888b0ea6271c21487b30f62171445680c3040e06d44718a5709e20f0c2bb44298fc210a21e1c9530afd0c9e7148ea31e360c8427d845507e6090c19d870706ee0d841e18e131cf20c9a1a6caf30102126c2358469092a28b439782b9069912e627d84a783ba1cfc19d44a3894616941d38af084e309c444b44a395e607e42b283ce86ff031c1bf449b83f209ac57944758f4e0ce2165ce79059511c63cc83fd19fe11e46474337866e0bc2144c6550511117635587a088a33cbc281420d817e142c106444995de1d6412781fb0c2910fe577869d0d2e21fc3ad8752882316945074407933616ac204874f0eee1a4c4b283650efa197a201c193032a28621fcc6810f350fde4cd8693125a25921f2c85b10ca2c0217cc4e705f10e7634b896487233bc435d42f984060be21c6c10f0cf6153a1a2c92b08fe0d12138c6930c41083634b8270831b063410687f086cb28c450c434b8806101c57f43458bc20b5219bc6710ab90cd60f882ec85f307c417b423f846a3a042dc823f05f104de0838671026d0c1e2ea8306864f24442ea8a59060f16e435182f98bc221b439c40958d1a0252109c5d50d4616e410942d584163c9c16a82f685cf3c9c17682d58a0607c2165c6a30d1e07c214fcef9048d04a652c85d307f604a2149ce97060d099e21f8f1484b31f4c2f142478fa63c5211fce871d3908d674285d88423150c2e1420f8a861702105cf5d0b65080e7ae85b683e33d7423a41cf89d62bb204cc4cf0131063e340818e83630b9c575413b82762bb20d0c3810a7506661088266807b009401e417b8f5a2bd20abc1570a5905de26f823e82af0bc428841098fbe042209bc2030e69049e6808a8a824328945208a2081b305bc30d40cf8882175a040caf50102036406781e315dd033e346804910ba237c12c8781031d02060408aeb0ef62b1a064ce13024d020606c80810b422bd2044c5630ad5020657a808108da03642378389019e02240cc8af481130224279804881130204579846315e9020657a808101b2078c0448aeb11122a7c3a58a3b1385022657a80d9086a2bac3a58a3b010225641c489c31116176a040c0d90102168457a408195de0364024815701920224577804901b2055c42e86610686266c34c8aaf026e2bac09080808113002c04440c98686032457a41578092055c57a819915e222744cc8a490719055e57a8af308c603641c48466826f20ec3bd864681b30a1c02440b795e617c414982148113266c0444099839e2722044c69906c9020657a85a509fe00043b2406195de358429485be80930124193806108c62bd2030caf500c22bbc3d6804880c3018442e8aeb00920c9c57a8b7315e6066406c808101122bc409b832700922bd4105808115322bcc575885d01b202245788a5116e606644cf8337072206c415e846d08de125434c8261066a) (ReplayFast.packedGroup 6 0x21b4351832b1cf1019e2a6801b0042020405180cd01a228ac2c8847f1de217c478284931e5e03547518d8d08e2005c6808aeb08f2323c0838553057a0e1c1ef8a01052e1154732817d0d7a019c00d8021014603340688a2b092623a2033ce29009e110405b8e2901aa3a8c5778d6107021154732810700ce34543888a5d13ba1e940a585d70b72178410582f703e2140c793892b10da25d47368755151628dc07881f903860eda05bce790426052c3d289dd1a2a2972051c081002e2bac0be838a810b008400d8af11492028c04280d1019a124c2de40a38b4616f2042c081002e2bac0be838a804329dc5aa8453010229dc2d28ea30b463cbc0108f05003611547328471002e34045758479191e041c2a986bd1b1a15a414b83df14023bc423f85bd14923454714804f14ba11044ee87a50296175c2dc85e104160bb40f885031e4e24ac43686a31cf2266c1fc40218702005c575817d0aca021427d83210042035434e80a30b32163414884ed094e1ca43cd40a38aca27ba010c085064213ec040856500360e0400b8aeb02fa11e415a847705ae0b4c16d8aef0146168c2c687610b7a277c4f28753013e195439587730ca2008436a40a38aca0e0405185490b11028e040801715d6021415e81af003611dc16981fb05ae17f43b0865100060b6c0be82b5064213ec2b2838101461ca419d824302a212b425440a38102005c5758085057a06bc00d847705a607ec16b85fd0ec21944001817d14562bbc00483810aca0b6c15a832109f611e4010833b0e5602dc087867b0cda044c58988c48043000c0108151095227fc53284ad0d2a21f412187430e561a5c391408580362bc404285a3149216f2042c56513dd006e06380811b1a11c400b8d0115d611e464781070aa6028c5aa817d057a2bcc061846b08d2125415682d307be280414b82b51de214542d28ea30b463cbc2c685990aca3c1c1c084551cca1af47098d150b3a297422089dd0f4a02ac2eb85b901b603f41908f1d09a21fa425a824303de110c21c83b705a20fac045808500360c2207ec5e104160bb40f885031e4e24ac43686a31cf2266c1fc40db8102028c2d28ea315e6030c7788e651b1a11c400b8d0115d611e4647810716aa05f415e846b08d2125415682d3052e154c1ef8a011c26167422084550d7a168c68a8a5d13ba1e9405585d70b723cbc7838f1b0bc2082c17681f10a063c9c495886d0d4639e44cd83f8818f028c57885a5074d030e57980a316aa159422940a395e615944f74097933e1a044cb40178e2e005a03fc99b1161019e57786611566112200bc08100ce16940d185150b3201fc1c08017040a1eac516874b05a615a45718af1036a0d942de84070e321cdc1228a47012e0fbc3df87cf07c6222c051809f138e031c0aa8b2f01861a741aa842302ea1bfc37e885b14e22c7a063c08105a612541a740c385a60d3a033c381002e15a41e840178a9a0204138871900fe28b40d185910e963bc40618e2915de002423885291ac2084405f83811cca36340fc8e13075e019c00a8001002e028c234846d06021a5c7828f2f0096049468a855d01fa110406385a5115a18bc10385c506aa196c3d9820d0bd607044e440c781023634238855307be280448883810f7e01fc23f84551cca131422e83cb1d4639e42ea81e10b72031c2f08c8f0416070c09482fb146e176a033c08103f2068c03381930b4611bc45140679c2609c438c8a2d0e9601fc23f80c315de002405f81a307023cbc68a80db0b4a16642c684070a3e0d94456862f0806081c73c877d00ce22b45778f0515ee277c4f28b2d10fa17144d6865b0b09019e07f869d052212541aa8067140a07743df83e31116027c4e381d1139e274c13140ff9d4602041c084711b1a0ad40848a0107be154c07f8a7107f10426040847115de14a46b082111b1a0ebc7788e2908aa3994027891108820c1c1c08e6514b20dd44038023078220a412181ef111607a44e340db83f2020438c8a2d0e9601fc5778009017e0e0426280db1cf2102434b8109018e033424a878d031a0b5c08d410981020ae40d740db870207e45308f05098a15642b0857900fe020468a8f2f08e22bbc2948d610422363470983af145a164423f8ef1018638a422a8e6503c2035406384951d46323c0c683cd05ae0b3c2a983df1402013c48884410baa16e42f0820b05ee07c42818f27125621b43518a59100e036c39882510212176a131c3e50b0107a613b832e83c302043b741c3898a0bdc1e582ca823715e42c88aef133619841e586fb08921c8c3df821b11161c3438781d114dd03fe1e6855d191e078416c811a81fb38a42e7804f07f6280402583df0aba154a061c27115de07e4144808100fe069c0d1846d08de12540d78a49038e0a942848463104613dc26987f105b20b5c516874b133e002405f83810e32070c4cf8009008e03f407f809901861a5c0f4895d01b9070e0c884930442166c0e1809f1132098c43e81e9071a107424481d105ca086c4fb80c307ae0f6c378895d0dee016c1b5428980fe2924456427180fe068c0408af11492071c0d381f904e211b423788a284e301fc5788a2d11d1070e4cf86970582085a0e0ca9907c9069e2d18ae28347068c102856908a5068e53b85a30b7a01fc5208081038228b453b85a311d238a468a847f1de2)) (q (ReplayFast.packedGroup 6 0x132c2698af313fa08ac1e78381006e15e422d875705320ea4013802f09260cec01c83e68127013c15b8a1d05de143416b8af30d06062c4be8a2b0a9a29dc26984cb09860f3c1c0884701c215e45778009021e086c04b80d30e2a1c6c210899300b602b4450805b0436089c2558af315da17b40e5809304be095c2c0842301b62ba4384410f92fa0e8c15f8185028618240d540e18006194c32b811f0122026e4458926806f15341e7844b01fe15e41ec8aef08b6009c33084930b02046401b408d9336190a031c75915da1004577404f8252013c57586070b4a16342cc85a312fa054406e8063011a1a1c3a7408d92fa181c3cd8967165610841c2826b0aca2524563874f09fa23541228aed044204c40548af102d61b14190805705920fa41b082ad07e20b3c1bc40639c2631ec27c8d4d01fa032c67f82f10d6617246c68a010b3a16944be8aeb0c0e2b447328441121a222c06e854d0b463cbc7518d5515e63c140d3847f06ca2bc47148d150a160b8c3438967165604c473c86c50d961154046816d0baa34a434d8e1b015638c4351886d063a178410582ed03e2140c7938a11116e27cc3818a34809f013c2a6838114c1013e094804f13122bac3038ad0809f013c3418aeb1476181c4be868b0d0e037428582170e821fcc0d78aec809f25f403182c90a9a2bac04d83890c7e043c02780630592026c1c4811a809f112c5778f2f141215e46c68af308fe3c145758607121a222c4428aed1a2a06bc07084151de20ecc3b6804f01222924365898d0955046e5048aeb0c0e24344458aed035e10541e583b8821f11b423784d50369026e03182c90a9a2bcc575817115d6181c486888511163a8c03188531c2631ec27c8d4d01fa032c67f82f10d6617246c68a010b3a3994220854d15e611fc7828d5501362bac303890d110a15341e7844b07020f2c2bc8aef01e21b2c0968b470955026e73c844b08aa02346b08d6b0136384c63d84f91a9a03f40658cff05e21acc2e48d8d14021674732844108aa17542a6844b1ac22bbc575815115e611fc78281a31de2323c2dc876d0012046c28e85e1021e386c055812e81373cbc68a82e3013602ac778821282e32bc45768a490702071c262819b055615e416b82d3133e14bc577412f87061a8c4c1886d116e24ac77c8f27036e0be2096c951129e25aa031c97d03822bb4504857915d6181c3628091064a037451d890d02a2018c44588850c7209142858ae5043604bc0968415075605c4473858483832bac30386c501ba018c285813112cd06fe70982e908360e0c34481128347068c57641b795e63c1423f86dc836b1ef41cc41a392fa2bac51d8607032613dc02c82d903360a6c1928601030a18e410d874707aa0eac0b884750abd066e16488410ced063663d8c8f018e18c20bac2cf0631046e63d876d0235055e0be898507160b5c54641558cfe21742d84135826a1b320a8ca310c0104f615b817d036504a6575884104e5046e6a68cff05e23554575815704de23dc1ff809b9a9a1a6c47b8a6b013503366a689f30eaa0f044e0850680632bc40288031084d013e73c845518f613e46a680fd1c260ebc0658cff05e21acc500804f1cca11042ea8e291222323c0ab80cd0d460bf42f08aeb15de358428e8113023639b42dd88391d020a4c0cd412593360fe208dce131c522bc40038b11133a1b4429e89c1150616b2003cc8f1c520c3c00341139c52163c369815e811b0e0404683f30769043e6bb8d790a4e1fb440b828c821328c439740819a9a0202083c2b703cd020618f808081ff0f741e984c481fb032c10740f59312193438185b481e3222c04889450769036e255821b027a1b2a003cc7b000d008e34385d0800f35344d78023078224cc00340cd94b2174c01183c1126623da003c76d000d031e63d867881871d7438240a391ee02aa044c9af05fa20e4042caf31e0a0d12040caa50d220bca00bc01715e9006e57889a50111005e00d8081002e2bac05182050f56078c4bb85411456222443b80850b55028e051801b002e2bac15e817d12ee26c454f8a2b1112195c43b81430e86273450f80d913ce17bc39981b30986030c50c80f51229030e00b8aeb044e17b45778081057a05f42d280d5054e104443f81bf036e07ec2fe8af3062e127a05bc1d703a607640ea8392814729dc2d285a3003625dc51588890b56150443b808581ea00ea033c2591df2082c13382e6804324ac79782d48037008400d84551cca020423880171a022bac23c8c8f020e154c107817d0d7a363404280670b46169428a8f2f1d4602dc06880cd052217c47788f0508fe28ac39b88e91a2a2c547148a5d13ba077c5008305009e1104051857d06a6222c59689fd1506384c4888a590bae16e42f0820b05da07c42818f27125621b4351832b1cf102de04080670b4a3a8c2d18f2f004214542c6859900360e0422a8e6508e2005c6808aeb08f2323c0838553057a05f435e8d8d056a11dc16b82d31c260a5c1ef8a010b3a1104778847f145616ac2de88e91a2a38a452e89dd0f4a386c0558e310bae16e405b8aef13361024559866107ee10fc52640b79cf21a8c436825904160bb40f885031e4e24ac1238af71df22cb4410888b1d0207bc5518e6c8147041c52e89dd1c523a8c3d2814b0bae16e42f0820b05da07c42818f271256) (q (ReplayFast.packedGroup 6 0x115473c854d145631ec27c8d4d01fa032c7098f2f126e286401f87871a2a340412d81830fae0b8c6aa86b31cca02042e4859d0882175403a804f15de2174346897d0702153436f86eb009a2bcc15b84e9104a20b407086cd0bd6024413e823080eb323c2128e1b015638c4351886d063a021c22a8e790d4621b47328d151ac22bbc3b683810a9a31ec2b2830304d6025c77880cd1cda3a040138f1b00ea27d2043caf31e0a11fc2f0820b056e0bb407081f1019a140c45b893080eb120c046404d88420e042b287270b2e1f443b985ed02220132033c5a5000d016e436831d0bc2082c17681f10a063c9c778892a807f1e0450c4039824a1694003403788aa25d2013c5d7104216e40334007800e00e452a400780720e543168039004e2bc40038a2b15de28242bc809b006e00e4027851315d900de0aa897d0c45009e01c802715de0e543164031837a02b2013cd4d000e00e406d8aed15e600c40ad8d150eda0e2401f862d1ac2115473c8e13068626d4714804f006e31ec27c80cb03be1af40638081122203f42e4859d148e3cbc0908a090af2153442e867f191e28ac4be89570b561e1c68084250f02386c0618e31085e3bc415b83bb104a038401380cd04c2042c17e808506263a047368e65039a03bc4e6819d01ed00fe003803900620d0c33f8a2b12fa16ac3c38781090100c65798007006226d401c8aed141228ac02787370b56060c02d8051011a1fbc12a837b007d016e003803115e616ac3c080db0cfe25f451587870902115473c8e1318f613e46a680fd0196013c01b81df0b9200e457686bd1a2a031c040859d191e1db44ab84251c36167c06185d5071218b46b08a090ac219cc4da8e291c62060c6808f2f0a9a0adc014827502ea03842198ef11052270406685070216022201fcb4504fd00c601c897d088a18fc261800701b62bb402784f7030228242bc83890a9a217433f8af3145600c442e867f15e628ac02d805100ae1c6c43a8087056e0384117874504c2050c19d89c7099e0db2018c0e914922b7415b8917015a043c14c83c5168e00fc245803100ea138a074c57901d2267c29740e9830215e45798a2b0fde245c0568299168e211420e815d13f6072c4c8848a81b700e4027851315d9028e08c86b681372bcc4fe881c812f000c54a8653059202441188745124e27a4196408d812e2bb201fc607108218f407886c4807300e42b283ce8073001c3468ea3009e384c63d84f91a9a03f40658af31e0a11fc1438e7915da345435e83371aaa1acc2e4876d0072001c57984a51342264c3d48a2b0d1a25f401f8889127e24f448083510f2d00fe709897d000e1a3449a8e2918f613e46a680cb15e62bb468a83370d663554143854d089635846b584a50702013c35e853f011a1db463d89db031a0b8c36f803e811b0bcc07e85c90b3a11b4261846f15de115477881810eda39e4515847f1e0a3a8c73284410baa16e42f082b70e2603840878c8f0fda127470d80ab1c621a8c436892b1e4e0be40db8ef9116e03344f98d0107820c3404d863c80733cbc2d589570392060c6808e6505c61154040859d088200e47788212807f0a8468040399a9a13e468a83371aaa032c35986bd1a020b8c0408e1303b602ac01482c30849009e3818134800f013c566804f056e009c4798a4b05ae0e2c07280e30d061534166838910ea00e450485791b1a24bc57989fd081e3cbc7788c7b09f2353407e8e13075e032c01b81df140216743b68aef1ac21d646b5845b11ee2bb468a8e291c361af40c689110e0a044c0038af313fa2bbc3ac8571148e290407480df145619840b389950b02202408c880f08e600fc29582310402024436285ff1432054c24040079cf210bc085845505fa001c0424039804e24bc027838b004e0b341c480e501c6153443a8a090af23bc46c682b711e6292c16b8aef1ac200e402782b7004e23cc577838b059a292c504857905ae01fa01cc4551cf2353401b8d6b1e5e31ec27c80fd1c260ebc06581df140216743b680391c5224445768d150d7a031c0c6869b0226386c061810b0baa0bf40428007862620e474080071cda34044178e6480ff19843418a2b12fa10ac20f8039133601fc44a808d074a086c27e805b110a0d8c48788ca812f075c02881ca812738a47098007135e34041c183a30fd9018e24882288073201404b4027804e15341c08a60804f2bcc01c89fd081e31ec27c8d4d01fa384c6c683af0196013c15b8a2b159a19dc01b81df140216743b6838b0d0611fc78280271e5e25f475183cf08aa0e04316857915de35845a387591ad604b422d88f71cf22bb468a8e291c3606344888705037e3bc41094039809e0adc5158af3159a19dc1c586830a9a25f453b8ef118f613e46a680fd1c2636341d780cb006e077c500859d0eda292c16b8c8f08fe3c140138f2f1d460f3c22a83810c5a03845778d61007215e44be8a2b11f6266c046812d07b203fc379894b0cc6098410d828b00b60aec4878360807335ac73c80391cca20bc680851d084a386c2cf8705037e084a01ccef118f613e46a680fd1c260ebc2ce847f00c61104535803880c728ac10d80050746061415f8609028606cc02a85ed15d900e60518212806f1db46478c7b1aaa04dc5764027804e118c53b4027809e143416b82ef056e2bcc049806314ee) (ReplayFast.packedGroup 6 0x26004856900162624003864f153e2224515865d038a00ec1c0844b075a21ec43889b1139a05bc4a6802d02721d0c4f886810fb60ac201ac0350016001c3408038806b00242b4800b1312001c10485a5072a12f429b868115aa222401a8a2b149e03640c584c3028603d2027c8890b4a2624003864f02fa1da41d082c90d06038c072861d022a17c40f5404d95d603143038a3106b5002600580070d02002401cc8891456281c0e2803a80132bb4005800715de00d4340863b00122baa01ac00700161a045158889038a00d4003800b111228ac0e281231442021c0138af2806b00ec50340279456222401d821d165a27443fe400b804e05ec4be80070072009c005805915da28ac35e80070b462bb40928381086e2bcc2c8847f1e0a3bc47518e791cca358463d84f915de14a41088e131b1a0ebc68a83370aa61dd4500859d088211542ea85b90bc2064c4be83f90d022b541aa89a10cd600d4237846d009a02fc027404d9a020b8c4ee87a51c3602ac351886d12563c9c17c81b71df222dc2d78685061d00d621880350af218d431b80d30592212442882ab084622943ec869480732bac026884d0c0e00e202cc00700162bb414380488017009c2d0805915da018c1c4833315e6001c515859112fa2b54030824d0092002c10d80bd0e76063a031c6830cfe19f2030c33315e619f43b580e301ca0b2443a863703f9016e575807500b501660138059000e2bb4004c1810712168421b8af3145616444be8aef001225f434688df165201243c0848080131a0456a80090cd60184237846d0f7a291415186370ca2086c3618a99153a20040b285790376019c2c340618712168421b8af30b220604159868115aa19ac4be81a10a6e00d42bc85610c6a018c31b865504720b2442488510f16108c45287d9139101660038aeb00b625f403a404f8c0e2134515886300ea0e3c46284d90482288c325863904a6291c3288a9d0e39009e0138aeb0c0e001c426897d007201365758607109a01ec06e850a807319140524027804e2bcc7828a2b0072013c6c68f2f000e01340138af300722bb40be8381000e169402c88e70ed20b2403f4059809e115473c8e65007236347098c7b09f22bb468a83370aa6083c1d786bd02fa1c7c06389dd03be28042ce8441191e169401380070f4a02ac77886a30baa2bcc5158f2f18f60bf4042831312fa23a42d58e8100ea39b46808412809b23a42d58e2915da1cdc4be8ea302fa39e41d480751a020134169856f0539013622a8e651c2631ec27c8aed1a2a0cdc2a9820f075e1af417189dd03be28042ce84410baa11fc0be8aef1ac21e9470d80ab1c621a8c436831d0bc2082c17681f10a063c9c50888b70b5e27cc187805905b201ac19c81591505009e01c804f15da021c4be8ea31de213ec1908565145636347098c7b09f2345419b8553041e0ebc0be86bd08aa0e0473c8f2f1cca001c3b683a907f20e7c18188f107d2013453885ed013e0fd464780c70ec60b1c577877500c21e942ce80ab08821a8c4368a1900ea34042098e6d1d02009c78d8f1d0d7e05cc50584ab10062b9a043c5a514a902062d282d90e3e0aa40848aea809f28ac0278a1880b71d9c575404f95da049401c8195009e169446080e301ca016c0038af307120b4c3c582c900ff1a0c515897d082a2b542de86370c5e19441308a47172e2a6454e84170131016e2f88566809f00e40038aef032a049438f85a5009e2bcc55986611456016c5778af315660b24522878b05ae1d4c3ac807e80b7016c341859112fa2b5400486370c5e194410d8a99153a019c12740758c0e0e3c06e86450a15019e3ee8a2e80b7001c5778af3156619844be82a30ea61d6c3ac868115e628ac31b8721043622140e28162809f04942d28a548073001c01c804915d900e623e877f0f02063a003c06712fa2bb4003839f15e1001e51580070072168c50c85bd07021534027840500b609a42b48abb03da047202dc03918f613e46a68e1300ea363403380070b46345419b868112fa24d46aa804f0e6e16342cc85bd080a28ac15b83810a9a038402d8067000e25f41fc8681126a101401c85a30b7a013c0be82b70e6e0e042a6856506061dcc538809f0bda1d8c040835f13be279457783810606159424b80a9090a023443f811d0b9a1602040c0670072001c03a8737009e10141c0830307f2159453885ed0ec635845778c7b09f2353407e8e131b1a0ebc0658d15066e1acc500859d0d0225f449a8e291222355435e817d009a031c34d80c306420fa41f883ed1e0e384c6c68c7b09f2353406580670072001c2d18d15066e1acc500868112fa24d471489111aaa013c35e80c70d36386c18f8a2b0eda06340df8e3102be0adc1c0854d01c21014797817d0b3216347518e7904d602a477882ad059e1fa4414823f012639ba02dc05b15e605f402c810705b213a4035810d04f60ce4253823b07c205742bc8299062a15ec4d385ec80b7031c579847f1e0a1db47518d611ad606340898e131a9a31ec27c80070b46345419b8d55009e1af434d8e1b01961acc5008e291222042c73c845501fa0ebc2ce80c30baa3cbc02d407580ce12942108039000e013c03a85a31456288450c8abb03da097203ac0070b463584577806712fa1a3449a8e290eda129421080390e6e013c35e8ea30702)))) (q (q (ReplayFast.packedGroup 6 0x168c2a6846f07020d1a02ec2b906fd015635e8aeb105e01741c2805503262bd423381f90a9a11b423784c5000e01e42a681f90d7a2bac29e8d291a4e079402f899d16220ae4446849513c2051431385df0172051c57782db050609f4398808b0501017600386bd15d626745888af5105e023c19d854d07021cb41db40558b462bd200ac4910aad0036006801505fd013e34e86990edd011e00b8939111901060238aca80572bc41d3800595da001c00b806d01aa169415c806115d605f420c85df03c62bbc020839500ba28ac51084fd005607e43c38a19007e20c40408083097a2a5c1858a6115e626d403289d3099e050c02a8977150e197445981bd0bda00144d5804e80cb001c0308aeb008201742d2839501aa005c0fc8a6115e626d4578817f145628845238121105a0ae40be841903c62bbc01582490a2e161c45c809f00022ac410a8065011211ec13e880d09ba1972041c007002e00ac515888911f22232027c2df0ea2115c16e804e810315e41e74061808201743bd8ac680bb001c3a68aec8067001c3a68aec8057001c00b81f905720e242a6888d086a023c56b808102860edc445805d016208640498007012e2bb40208007086a005c15c808f15ae07e42a68389076e017404080b10b4a24dc0d88a3d0132001c00b806d01aa169415c806102fa106409f81f915ae15341c48435011e0edc02e808101620864015803301f211142168091067e2ac40418737078e0d8204ccaf111d22bcc52a40978e9a2bb2049c84b008a2bac1b385c7048a0d5c360886880c3001c00b888d02860d9a020c06115e2267c020806115e2183c07380df0126064c5764093800e0ae406a806d0b4a171c20c84b080c3029c0034041800e01b406a85a505722bb40c984190c922bbc3a6867f03f222ac16d82cf00c20d0c57885b10126222c04b8007002e1924577806d0e9a19fc06a85a50572064c20c834315e216c44cf834915ae07e44f08435111a15341c4813f0bd22ac4041809f008201140a484610dea09f400286b9013a086c0508af30eb2234446d875f1345025e57580971476027410d82e515e5024e1a18af10692001c00b82b915ae023c0fc89e1086a22342a6838901aa01b42ed8acf077a2624444882f15d613340bb813f0bd2020c02281a5033e149410c80b5116a0292030c00703f201b406a85a515da1924577874d07121c94210809908c619fc053806115e2026c0498a92814b143c1a540998b4a07e431f409781d603b407d409584da028c5774093900a2bc2036c00700da2bb43a685130d5a2baa036caa915d901a60368069045901e600b800680e701cc03c40918d561de2044c04503ae006a03cc0790459021e108820f0a5235340654083857200340fb8083013e0412042c3810a9a1aa2040c4350bb500d63e3887d1211005e00b8aec805b3a8c2e7814b005a1a8c2dc803480ff005c576407b94ba018a03ac99b073901ae57a854d03f22982033ce7908aa26fa02cc17d00b100e622a8e790da6052c01c4063822e1e44301858e80c315e41e7402f9de200ba02dcd6315de119410840219de2033c0104039801e275c01c404f8e36086a017c259053e00ba01ac5e110da00d2010c5b9004100ee778847f04b200d6495802f805e00d40f882ec807321b4740831d104200ea010c6a310da3bc423f8020806f08944eb804f006e00e2011c455004501660ca8ac715d5013e22a80ce8043178401040398b7221b401c403b9422179401782ed03e20e4401d40399256096401c8035066901361c080ae80932bb41fe83cc80773ca422840399e4e080a01acf2708a100be797820a805b110411a4027951e175a011c5a90bad006e09e8aea8023118c563400795ea07e4003400f9cf211543514007800e2bd2005ca3b10fa1382004c321005d001e0048af1000e002c007862500922bb2007c5a5001e002c0048af100220da43c0877f012900461c48011086e2bca008c00b00122bc40078a2b007e1e1c04a400f8016001c0248aec80170024578800b12fa0e7a005c00b000e25f402d400b87120024578800b0046062c2d287a3001e11b453a8aec8017002457885a515de002c008801b00220e242d2843680372bcc1888a4913fa2bb44d481570035008e51583890b4a0dbc579833108d611a450c8aed0f7a2302008c00915e20dbc57985a514a9002e2d2800b0712004421b8a1d00122bc457983691b1a001c73c8c8f0eda2bcc23f8f051cca389c57885191c26358463d84f915de14a410883af0b9e110422a85d51de22bb468a86bd026e031c2a9877513ba28043d281db01921a8c73682fd1d021784189892b1e4e0be40db8ef9052616ec4be8a8500ea049a008c00b1cca00247138af10a3236347098d6118f613e40038aef0a5208441d785cf0882115473c85d50b4a3bc47978aed1a2a1af40be86d9066e031c2a9877513ba28043d281db01921a8c73682fd1d020c4c52a80848017002c0038a9f0b4a0e543d189cd009e2bb2005caef00122bc45158889000e2a7c00589890cba04ac5158889153e1694008898b129211ac46a88db15da03643de808105520b5c370400b95e60da44e1814d000e2bc4515888915e62bbc54083228013002c4c480070c9e0024575884d004614040264009800e002c01a80090b46169443388891456071451080270275) (ReplayFast.packedGroup 6 0xc2a682c5011e399473c8455004e11fc1b7807d15e238a46bc805111ee008c016402795ea0e04010805500de001c576817d0002153409f8af300d60d7c2cc858d08d2125415a838107520e9c578805106421ac41b0837704850096595899b0cc21ae43ce8af90df5008e782840d06bd00860008af500aa0e040fc8a2b15da05f451084fd007a2bcc0358295162a0e9c578400195ea01bc2a68007058a023c0008aef03e608dc06080210d320092010caf500de001c0008aef011e07cc11b82c5027e2bb402e80d10d3a00ac194808300a5000657a806f000e00040fc8a2b002e00446c6854d058a023c6a680210702249c19d87c11432222c5768d15121a11e43c78c8f1a02096c03d40218042384c0118e2915ea01bc00381f91456005c2a682c5011e0e04493833b0f82288444586e480470004369802115ea015403780071de2005c6c68d4d1d4639945768d15012211e464780490d66024c50089110156008c2dc802715ea001c51580870286153400b85bd15ee271c4458352804f04941d48381001e0cec43686b100762bca010c02b15e9000657a805500022bc41c0806f0a9a001c162808f004207e457a40218e8a0cec3e08aa6800300040258021000e2bd402a806f027e0ca42a6808f067601843e08b2b0d4228ac3c3809b006900862d58831004e2bd402a806f000e04fc02583290a9a00041a98aed14560cec3e080950d622bcc4ab8f05011e018421d84391116025c6b084551cf235347518e6512d2008402b89ee804334043cc805b0196384c00382c51432232c08f89e700f223644e0825b028638a41be86650b922a942ce8911138e00844fe8abe80af15641ac404b8002015457a854d000e0b14047821f0086012c06b838108be0cec1a980610f82222c21c843b012a1ac45798aed00ae28ac50c8a21023e1b9427e8aad0432089c03485590ac222bc03c8143161101a601389ee80972bd4003821f0002023c19d808500c100060138af5000e0004021806f000e0b142a6808f00e6050403c86ad035228f450c400195ea00040378007011e1534162874503fe01a403b8073027e0ca410a85ab030609fc34f8aed140a0b5c0408af500de001c162854d011e01a4039814100ee05e413c874503e607ec2f581330bea012c1db408195e613ec579831b093d0006003806f011e15341628745028201cc00089eb008611f403cc1830ef606ca013caf500de153400382c5011e02340408001004e01cc3a28141011227ac0c1877b0115009e046808115ea0274046808100aa2bd4037854d000e0b140478ea30af2148c290822f028628ac0c38a2910fa271c57b833b0aca384c03087c115e6037408f847f00fa274c4e08261044e29247148af10e0e01e40488aed08aa39940378d4d0f1e285412d86b30b922ccc01380830d321a7402e409d83f22bd41c08af500aa01bc003887d14521534047823101ae0cec03087c1012a027404d8908813b27a408e409b8cbe25443c9409588421a644b4408d8f02026a040c085010102265158a18810b001c02a897f10362bd4037854d058a023c0fc8017010e02640a18a2b0f0e085c3e385f5165625a4041838502661084493888b144228644e387b5023e20ac0b4819704fa086c2c182270af20472040c00715ea023c00b808480fb08c411786e9014501560028af480972bd41f981f9079e0efc1e583c9000e0b14047854d00de022401e85bc806f28b450c40279de201bc6a68aef1ac21994552891114b200dc01386d30b7223dc01d8d8d10da2ad432c800e807b02440378d4d0a9a001c04784fd14922bb41628745126e096c3598ef10206050c4f080791c522bc422a813f1cca000c00c83c100a2075c34c8e130b5628ac15f85c91576060c04a8b331ac22c540468d790cca01f4552891114b2009c01e897f086a2cac751800f0b7221b401d8f05081a09aa01ec54d0e8a0e04337805511160a044e3828513aa0582012c081004a00f44cf80f2804b00f40128af5011e0cec11e8060807b012c578817b01361dfc3c0824b140e18ac01e409b94562862025caf5004a2bc4041808f0a9a0e040254083886a25fc595808312d101662a6808f0095004e49b8058801b004c00640178572005c56b407f80fe001a036c06d15d5026600b844c812f0e043164087802e223202dc08700b5024e359814f06e501e668a8079072d024668a80791a9a0b8200bc017000d0176169847680b3001c02c805c8117010c0d9404b80960eda044c7450702249c3ca82188107108412e406f802e001a004caf115e6121c0c480090aca0c84037400995e213bc0044081800a2bd2036c2c5030212842ad401595d6110c22788af002900460088aec80ab154411980bb076d012e05885da8023004457986bd15d601b40258055145a34a42d58785057d01b602a86bd15d60044579806d08b22bc418a8a2d000e26745888d29158e1e24565808f0676020c357808081072c444ce833b12fe018457a4081867a22d4462406d81662c4435e8aeb0a7a1ccc51680071a5201b43c284cf139212f4047859307620e14396406d80aa16aa008c0070d7a2bac4ce8b111a522bd40fc801100aa1af4575806d1a510046047833b04d60e042a68061076a10f43578789002101b65188acb0f122b1a032c77b048a0172030c54d07020eda02fc1f515ea)) (q (ReplayFast.packedGroup 5 0x4457684890792168c00b8a7700be003c043846d091e052443a802b06820642006c381000e00344bf800300b10036003800d15da001400080110b4607e40278934801b00343468000801b00140008aed00222bc427b85a3000615344b38969000e0e142c98a7709a61232004c001002205ec577400380020014009800d15e20014000801115da20bc5758181000616542c5800712ee222404a80151456131c26b80410cba06b4175869906aa111c2a080f3001202dc48e8921134225b44e18aef099e06e44e789d31616217412b8260802b28ac0e6400d800a2b84000400380560004008800d08de11b45768193001e20bc575801515da00144bb81f9000e013c1cd8007102a00040088aed0572003c00681f903260abc0008aed000a004441784f71456000c26984c3008206b40188018802b0d0410a801d10d50036006882f000a001c000801115da0ae4007888912ee07e429f854b0a8e286c0c982af05b60b3c51589c3119601040a182eb06f2006c00a81bd15c21324213400d800a2bb44bb81f9000e013c1cd8af0800300042d18aed000e064c00681f90ede03442498a76800328ac0038087028600040028819008e150200ec043000d006657585ed00d9004e34c88e0802300445158787000225dc01f89128023001457a400f805200aa001c9770129000657a800115d624dc015803300060e9c7144003800200440018cff0f3234542ae400399fe1e6403f8d4d019636340498033024a00cc576838100063c1c579800119fe1e6403f8d4d0196001c15c81f913c23a8c00b80111b1a2bac7328e7908aa15945608d15002627a42ae8c8f0e0e1acc52e8a0100c6384c01c4003800200cc5758003003236340008cff0f3200cc03f8d4d019600445758d150aba1acc5008a2d11d2024c7148aed000e07e47518e651cf2115401b8ac100ca323c52e80630296003c436831d007500666c6800119fe1e64019807f1a9a032c0088aeb1a2a15743598a01145a23a40498e2915e22bb423f8007057207e44f08ea3002e399478283810032000457580330005006673c8455006e1594560806513d23bc42dc8c8f0e0e2974031814b001e21b4017806713ae384c36940038b5610243bb877d0cbe01d2000c00715ea01bc000802100322bbc340800280332bb40be81f9011e153404c8045003e007400c82c509320b4c13287690b321634015819900a201c40e7400380022bb40eb802102fa2bd4003847900aa28ac50c8a2109fa00940018d61157600aa001caf500aa01bc6a68d150042001c5768479191e012433281f91456288427e8d8d01221acc500814f0002075c0be8ef10782) (q (ReplayFast.packedGroup 2 0x440268af30012004c11180070006217421c843b15da064c00785df059e0dc4272800b02a22d0c1d4877b09a61fdc3e2881b0c262b22009c1f90002000c008854d001a001c5768aeb030210e421d838109120d1c02b84c30201003600085a30021000e0fc8003000e023c2a68381076e19bc56f800d0002) (ReplayFast.packedGroup 0 0x15ea00142a6800d070207e41a386730002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40408240800240000004000a00000000000001000a010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40408240800240000004000a00000000000001000a010000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40408240800240000004000a00000000000001000a010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 85, 87, 100, 157, 159, 174, 202, 205, 219, 226, 229, 235, 242, 250] 0x40408240800240000004000a00000000000001000a010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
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
