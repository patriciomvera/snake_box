import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x13783e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14685c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe6dc638a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023846f8dd)) (.fork (leaf 0xe21a433849) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2744688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x102dfe260)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6585b)) (.fork (leaf 0xd219422825) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11d88a)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021e43b869) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf5de4258)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1b43584d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc611421803) (leaf 0xdc5b124a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10de14426)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b859)) (.fork (leaf 0xe619431843) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb5d64234)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1d432835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee5d5254)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac2582b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd55a3246)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xee19c1b827)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba15422815) (leaf 0x10960b264)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xde1a433847) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10a139) (leaf 0xc658523e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x79072)) (.fork (leaf 0x18628c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfcdf23e2)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1bc3384f) (leaf 0x148689288))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xe0dba372)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3344e88d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2026a)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0xea1cc32835) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea5cd252)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea39471865)) (.fork (leaf 0xe21a432849) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd1d9c244)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19a2b44680d) (leaf 0x151872))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x105603262)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x87)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12e82c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c4778d1)) (.fork (leaf 0xe21bc3584f) (leaf 0x145683286))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdedb624c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xda1ac32863)) (.fork (leaf 0x1422644b889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x110e1a268)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be3746d8cb)) (.fork (leaf 0xe61ac31843) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb9d6c236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xfe1dc39867) (leaf 0x14a864))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd8daa248)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x133836)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba3546689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x12620c09803)) (.fork (leaf 0x13623445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xffdf825e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61dc39833) (leaf 0x14585a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe3dc037e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2d4568a5)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13683c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1be17c2781f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf21d439835) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x129822)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21a433829) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122814)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba1540e815)) (.fork (leaf 0x19a2744888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x103153) (leaf 0x103e00260)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ca1b432845) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c460881)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf7de825a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3946686d)) (.fork (leaf 0xfa1b43282d) (leaf 0x143856))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1348b8)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 23 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23646b859)) (.fork (leaf 0xd619c31823) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb7d68236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea1d432835) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12b8a6)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x124818)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde1ac1782b)) (.fork (leaf 0x16626c49883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x10a60d264)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc7d8830e)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x640a813024043084)) (.fork (leaf 0x15226444809) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfedf625e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f63cc71873)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3545a895)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114e2226a)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xce19431823) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf21d432855) (leaf 0x148860))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12a8a4)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d2394628a5)) (.fork (leaf 0x1d21a432849) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x123816)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda19416825)) (.fork (leaf 0x1a224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x106e06262)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc4581300)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x5b036)) (.fork (leaf 0x14622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63d4798b3)) (.fork (leaf 0xde1ac3382f) (leaf 0x146685286))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdfdb836e)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e440879)) (.fork (leaf 0x1722644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x111e1c268)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 5 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f63746d85b)) (.fork (leaf 0xea1b434865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ee1dc39837) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf3de0258)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1b435865) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12589a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1722d41c835)) (.fork (leaf 0x1aa2744c895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10ce12422)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf21a433865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1322240c809)) (.fork (leaf 0x1962ac45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1308b0)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe5dc4250)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2ec568ab)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da394668c5)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf21d439865) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe7dc8250)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21c434867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xced96242)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19a2b44688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1035ff260)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbfd782ee)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43a839) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12d8aa)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xde19c27847)) (.fork (leaf 0x111195) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c64859)) (.fork (leaf 0xe61ac33863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb6d66234)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xea1942a835) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xeedd63aa)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13d673282))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd5da4346)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xda1ac1682b)) (.fork (leaf 0x13625449883) (leaf 0x153876))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x109e0c264)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee19c31847) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc758723e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x610a212422843084)) (.fork (leaf 0x15224444809) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12f8ae)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x108a0f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12789e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x17a2d44e895)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11462126a)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe619c32863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeb5cf252)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21a432849) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd259d338)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1a224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba15429845) (leaf 0x105e04406)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc357f2fc)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x4f01e)) (.fork (leaf 0x20220438841) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc35867) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdf5b736c)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11161b268)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ca1d432863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbbd702de)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3ec798db)) (.fork (leaf 0xee1cc33837) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12c828)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21b43584d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd9dac248)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15587a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10c611266)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x18620c21803)) (.fork (leaf 0x13623c45883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1005f93f0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x128820)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2dc578a7)) (leaf 0x3342e84f09c1362484501a)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x116e2626c)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 77 [78, 79, 73, 69, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021842e859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1d439835) (leaf 0x14785e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe95cb252)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239471865)) (.fork (leaf 0x1d21a433849) (leaf 0x140850))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd0d9a244)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x131832)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ca19422825) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11e80c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x85)) (.fork (leaf 0x102a03) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf8dea25a)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10616d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12681c)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x109159) (leaf 0x110619268)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23646a899)) (.fork (leaf 0xe619c31843) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb8d6a236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xf21dc39837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xf0dda256)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd7da8248)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1622bc1882f)) (.fork (leaf 0x13a2644a893) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ae0e264)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x120810)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1922a444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xff5f725e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e638c59873)) (.fork (leaf 0x1e61d439853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe35bf24e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c4e89b)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11562326a)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 22 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a899)) (.fork (leaf 0xd619431843) (leaf 0x139842))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3545a875)) (.fork (leaf 0xf21d42a835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xed5d3254)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea394628a5)) (.fork (leaf 0xde1b43584b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd45a1246)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1941a825)) (.fork (leaf 0x1a228448889) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1328b4)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xd219c31847) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x102139) (leaf 0x11f80e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6a054)) (.fork (leaf 0x14624c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfc5f13e0)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xde1ac2782f) (leaf 0x144858))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe05b9370)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722844c889) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xda1a432825) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbdd742e6)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf4de2258)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239464869)) (.fork (leaf 0xda1ac3282d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb024a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10d613424)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xd219c32829) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121892)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19222424809)) (.fork (leaf 0x15a2444688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1025fd260)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe65c5388)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17e2ec5b8b3)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11862926c)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c63897)) (.fork (leaf 0xbe16c2781f) (leaf 0x1378be))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba354668c5)) (leaf 0x17a2844e895))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1468dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe75c738c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x202384688a1)) (.fork (leaf 0xe21a433829) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xce595242)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x102dfe3fa)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1ca1a432825) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbf57723a)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1021e43b839) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12d82a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1b43582d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xea1942a845)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10e615266)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe619431823) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6565234)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d42a835) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xee5d53a8)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ca31452865)) (.fork (leaf 0xde1ac3182b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd5da4246)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x12e25449883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10960b414)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1a433827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc6d8623e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x13224444809) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12f82e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0xde19c2782f) (leaf 0x148689510))) (.fork (.fork (leaf 0x102145) (leaf 0x12781e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3345688d)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2043e)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xd619c32863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ea1d439865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xeadce252)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1d21c434865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd1d9c336)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2444788b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x105e04262)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc357f23c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x4e01c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfadee25c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023c4688b1)) (.fork (leaf 0xe21bc3582f) (leaf 0x145683504))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdf5b724c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xde1ac33863)) (.fork (leaf 0x1722644b889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x110e1a432)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xe61ac31823) (leaf 0x125643484))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xba56d236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xfe1dc39837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf25dd256)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xe21b435865) (leaf 0x142854))) (.fork (.fork (leaf 0x10a13f) (leaf 0xd95ab248)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa2744a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1338b6)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba3546685d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xca58d240)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14620c11803)) (.fork (leaf 0x19623445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10c151) (leaf 0xffdf83ee)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61cc31853) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe45c124e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394568a5)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10aa13) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1d439855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1298a2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d21e434867) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x122894)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x108153) (leaf 0x103e003fe)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ca1b432825) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc157b2f4)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf85e925a)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3945686d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x144681286))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdd5b3364)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1c61ac33863) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb8569236)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x112a23)) (.fork (leaf 0xf21dc39867) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13e675282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x124898)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1622b41882d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10a60d418)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc8589310)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19226444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfedf63ea)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c5b897)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114e22442)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 22 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe61ac32863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf21d432835) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xecdd2254)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3b472865)) (.fork (leaf 0x1d21a432829) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x123896)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x16228448889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x107607262)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc4d82302)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6704e)) (.fork (leaf 0x18622c41803) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfbdf03de)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63d479873)) (.fork (leaf 0xfe1bc3584f) (leaf 0x146685508))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f44087d)) (.fork (leaf 0x1b22644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x111e1c436)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xda1a432845) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbd5732e4)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x110a1f)) (.fork (leaf 0xfe1dc33837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf45e1258)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a472869)) (.fork (leaf 0xda1ac3284d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdb5af24a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10d613266)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xd219c32849) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x121812)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x15222414809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x101dfc260)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe65c5250)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc5a8b3)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x117e2826c)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c63897)) (.fork (leaf 0xfe17c2781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3946a8c5)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21d439855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe7dc838e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433849) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2744888d) (leaf 0x150870))) (.fork (.fork (leaf 0x101153) (leaf 0x1035ff3fc)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda19422825) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc05792f0)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023fc60881)) (.fork (leaf 0x1021e434839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf75e725a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1da1b43584d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdcdb2362)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2644b893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x134838)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646b899)) (.fork (leaf 0xd619c31843) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x11b806)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ea1d432855) (leaf 0x1498e2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12b826)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd65a5348)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16625449883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x109e0c416)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xce18c23827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc758730c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x19224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfe5f525e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1021c436851) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe25bd24e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1ba3544e895)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114621440)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xce19431843) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12a824)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d21e434865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd2d9e33a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1422741081d)) (.fork (leaf 0x16224446889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x106605262)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc3d802fe)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x5702e)) (.fork (leaf 0x12622c41803) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfb5ef3dc)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0xde1ac3384f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdfdb824c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c440871)) (.fork (leaf 0x1422644a889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11161b434)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f63746d89b)) (.fork (leaf 0x1ca19431825) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbc5712e0)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12c8a8)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23a472869)) (.fork (leaf 0xe21b43582d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12581a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10ce12266)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21a433865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcb58f240)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12222408809)) (.fork (leaf 0x19623c45883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x130830)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61cc29833) (leaf 0x14c691520))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1288a0)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1622bc568ab)) (leaf 0x11219b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 12 1 2 (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021842c821) (leaf 0x138840))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb155b2b4)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xea1cc32855) (leaf 0x1478de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe9dcc252)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da39471865)) (.fork (leaf 0x1d21a433829) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd159b244)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x4207c0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1318b2)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x11e88c)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3345686d)) (.fork (leaf 0xe21bc35867) (leaf 0x144e82502))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12689c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd219c32863)) (.fork (leaf 0x13225c4a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x110619430)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23646a899)) (.fork (leaf 0xe619c31823) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb956b236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3ec798db)) (.fork (leaf 0xf21dc33837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf15db256)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd85a9248)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2644a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ae0e41a)) (leaf 0x1ba3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x120890)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x11620c05803)) (.fork (leaf 0x11e23445883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xff5f73ec)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc024e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c5d89b)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x115623444)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c6a859)) (.fork (leaf 0xd619431823) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1d432855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeddd4254)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea39462865)) (.fork (leaf 0xde1b43582b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd4da2246)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a22c448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x108e0a264)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1bc34867) (leaf 0x13065927a))) (.fork (.fork (leaf 0x108139) (leaf 0x11f88e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x72064)) (.fork (leaf 0x18624c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfcdf225c)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe0dba24c)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b22844c889) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11361f26a)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1ca1b434865) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d80a)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023f4768bd)) (.fork (leaf 0x106a0b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf55e3258)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239454869)) (.fork (leaf 0x1da1b435865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdbdb035e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba15426845)) (.fork (leaf 0x1aa2744a815) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10de14266)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d21a433865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcd593242)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19a2444688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1025fd3f8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe6dc6250)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x118e2a26c)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x135c12c40f59b0e03d46c4428d936a09e2144c62f01b50a1e4aa82a30235043e01780270042043c102428181ce1de43fb409f813e2552138ccaf198909ae68c80f31a3509866d4826084d3272c27f42658dda2562131c95b09ba0d32058c0b11b6509860588db084bf14044d984f884bb031c06587c084b709ec4d88276817f02fc06087c084b3104c25240b38ce202cc337420f8156083a127c0b9016a19b2107c20f01cd08de4ad84d7069d02de05d80b70cd908ce31a80e6821f0094013810f12c2256c26b84250949083e107823181921f02117c51509f9043e012802312a62554087895b08061024435822d04ee26c413d422d8bd624e442a420f8156083a115c95709ba0712114c68d0d2225b2112cd5308fe3552058cdad01ee36ba057c0af016219b2111c6cb0d92036a110c6c50d86036a10fc5e50c1d084e1008276842319bc4fb866c83b7076c4ac420f818a039a0f3c9530e6e079a105c77f120e229a0e1c1c312b9082636285e50b5508164ad8205138a0d32102c35112b5027e04f85cd12b1076e36081da84071dcc3e141e792a621ac2f5860e83cb0c2c18280d283bf255c0b484d90261076e4ac89230dc5075e0b48468838b07144ab41d591e625820e8c4250a6a13e20e7c87b10fa25b20dfc819037d072e431885d12d9070e0d987f3037f207407341bd93721b6a0ddc91d121a13fa0dac959047e268411d41b392ba1fbc06287f2834f0de41ba80d283130df41bd80d2830f100c2048854830b0d5c1ae80e48307373c6ef4133826630a20c0c133184d05fe0998c2482fb04cc611417b82663082048c091168105e60488b3e82ef024459e417581222cea0b9c0911671042e0858b3282e3042c598416f82162cba0b6c10b165905ae0858b2a8233046458a415d82322c4a0acc1191621055e08c8b0e82ab04645864153824a2aca0a8c125156105360928aae829704945564149811e2a4208fc11f1501051608f8a7e824304845394129824229c2084ca630252042452a41418252294209cc90d0b7a1b6a09bc309095d04d634586330ce9012602480d2822b04544aa4133983a000460f41318382255a091c67513be19ca08eca891516025e2df809712b9046658480ed1615042e5938b29020b0414321816d12b104160b5895682032c5c4cd8b1881ff2d0c5a280fd834619844ab4091966a03c459b400b80162b94579400b826202440928ab5021a2a9c0918a97023e2a1c08080ff020a042c08c80fd001637746ed8a168017002c51240fd81fa28ca08cc1191479042e0858a4a820b041452d40ff81fe29aa080c11d14f10246092810d011e047c0908ac915962adc55c8ab315462a9454c8a93150229cc09981090202294c52a8a4f14860244520413394c62974083895482632b7c5664129825228fc0748a40825304045214125955203bc555410d811e048c54a408f824a04a40868109020229945338a5f14a629545278a43011e2902094c12114e9049608f8a828247048c090811d14ed048e08f8a84824329b40018a6e823f29ec0758a7c823b03fc0868a6881ff041407f8a58820b042c0828a48821704640858a3a8233046408e8ddb1bb2285208ec00b1445046607e8a30821b03fc0848a5681ff041407f8a46820b042c0828a388217042c0868dd91bae284a086c00b1441042e07e8a2e821303fc0808a4481ff041407f8a36820b04140848dd71baa2842084c00b143d041607e8a2c820303fc51a8101020a374c6e88a0c820b002c50d410181fa28a207fc0ff020237546e98a0e8203002c50e40ff945603f64a78a268017252c50c40098012277400540f98012276c00540f78012276400540f58012275c00540f3801227340054007801226f40054005800a25f400340f1800a25ec00340ef800a25e40034003800a25dc0034001800225d400140ed800225cc00140eb800225c400140e9800225bc00140e792a225344b440e5929e252c4b340db929a25444b240d39296253c4b140d191a6002a067c8d100150336441800a81971e7400340c98f36001a063c799000d03163cb800681871e5400340c18f1e001a05fc78d000d02f63af800a8177195400340b98ca6001a05bc651000d02d632780068167193400340b18c8e001a057c645000d02b62f080068157176c00340a98bae001a053c5a3000502962cf80068147167400340a18b36001a04ac599000d024e2ca8006812315c4001408f8ade000a046c0070ada0012045c0070ad60012043c0070ad20012042c0070ace0012041c0070aca001203fc0070ac6001203dc0030ac2000203cc0030aba000203bc0030ab6000203ac0030ab20002039c0030aae0002038c545001101be273800880db0bd4002406b85e20012034c2c70001019e162800080cb0b0c000406385760022030c1830009017e0bf800480ab05ec002404f82f20012025c1770009012609c8000808f04dc000404581660012021c0ad000900fe0558004807b01e4000403580ee0002018c06d000900be0338004805b0194002402b80c20012014c0310001009e0168000804b00ac000402380520002010c0270001007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xeb65c883ab96f605ce5b3816b81fe2d4a0aacafb025103fe17380ff02e605ac58d8af902a903fe07f8b4685cf2b9c171cabb15a10476527811c8307293408e41538306054c1718dc482a7054c6e6418383060b9c1718dc285cf054c6e540f581ea36141738d7a81eb03d46c742f585ea360c1738d7885eb03d46c642df85be36041738d7685bf03d46c5418183020bbc68b418184d6348a0bfc17f05de34520bfc26b1a4105f60be82ef1a2105f61358d1c82ef05dc0be82e1188d05f61798c5482ef0bc4631417582ea05dc1708c4482ef0bcc629417585e231820b7c16f02ea0b84621417585e631420b7c2f118bd05b60b6816f05c231020b7c2f3189d05b61788c5c826704cc0b6830b181905b60038c1a82af06040ab830b1815055e0038c18829705fc0a5830b1811052e0038c16828b05f40a2830b180d05160038c14828305040bb8121163e05ba0a0c0ff169504a6094817502da055c58e412981fe2d2208ec14b05be04740a2812902820bd21d4cd7d05fe35fa16bc9550812256a027c04f12b1012625484af0356012215ec0eb013a0af20cdc68f05ad04ee076819b02ca04ea143c9530bc60a1a104c0eb04110976184895a83a307444b0414d818e032c0a6825c874f1a244ab43a589fe25821d1c4f912c10e662808960872f1bac4ac43958dce25621c9c6e912b10e463438956871f00043b640f781ee24b21c6c60f12a50e2e308895287131fd44ae43878fe22572164c00105910e163f9895c870703b409d437387622572079c0f308210dc6078865880fb03ac03e435581d200ca0e3c1c712ad0d4e0768628847308e44ac423b8476256211ec23d12b103e607c894086a30d4c4ad43498692256a1a7c8f312c10d364778960869723dc4b0434791ea25821a2c8f112c1044e0898954822304444aa434389f625821a0c0eb0b550026004855282b31a444618672829b28243e3412182b205345668b0112aa2b945748ad302422adc06f8ab8829b2b940a6433f85460a0a011ccdd0046337a19ec3150636034a19cc957033a058c098433790a2282442a433596ee1a4c5bc4333883e034a198c0090aa5045e08b895485eb0bd4530414d829a2bb2172c2e51b450cbe1728da0823b047454642df85be2a72194c95d0efe21cc3f743278432267410e43258efe1fda191cc8d06be323a190cbc70dee2f2218fccdd103e337a017c86b005e214c3d180da863b231c3e5431985660c5c429430b98060464600430397aa2f5c5e38bc9177626ec5d943018dc6256217fc4df12b50bf60b4847085f710a417cc4d904bd07260e4895685ef04643aa895712aa138c02d81308553059c0b289590eaa255a12fc4ad138e12920a8c95b060e100c16241499036205c4b64125832e0a2c13f411985522552086c25f12c1042e0cb827882030f0440f895c81f70d3c4ad409181d215ea047cc8d06de323a005c10105ee0244085811f164a04640a881490016023c0868125160a2c1c56680fb15722bdc54585f912a503ee5488aa505f22adc57a8a9901f6255217ccab315422ac45638adb15ca2bba0a4c14915822b3456b4151959a054456d8af100162c1a17bc0ff169d04065b08b5f05ee04045a842f7823e2c840b8817902bb03fc5a6411f82ba0bdc0a68af1023e054456e42f7960605345728aec829b047c56b8acc8243042455e411f821205245614109829a0bdc17c811f02420bd408442f9823a2a3a17bc2df153d0bd64aa8a5d00ba297a003cc0f000e3042179cc49000a312a178cc5705663162177cd0f10fe3432173cd75119235ca172cd9f05823672171cdbf01f237020a9cdc7001237220a8c149158e054c16f810d154505260a882e3023a0522171c2df1541047608e895285c3256c61e82ed187508d611a895885bf2a6404f8a9a85bb2bd457b86170c2a039a16dc7a310d6160c3e142d990d616343d087c285af161c33b42d38b6e1b6a167cd53090a3552166c8ef12c108fe11f8958826f135c09b42c789fa2582162c95b030a039402882048587015c1a442c19216145c4b041ed83d607b406942bf8c26254a15ec1ed00f90aee219843101a50ae64ad834f06a626144aa42b78fa61f7407342b592ba1dfc4308907055d0ace18e895a856325743f98a070fe90abe3f7895c853b143c20d8502809f08d411d804f05370914072429990ae27bc42c4297895a2724253405d80ba256a14ac6190c3625b2143c5b30c1d07064ab895b04c613741158349038201ac025c04b01c908de49181df12b1076e35f86bd02371e8406d402f8f42214a013c6ff0df225b2011c82b104a039a010c02f004e00840118204821f0d344ad40c596fa2e4a012cbc704922f22011c025004e008c4b0895b016b109401dc4d7094900e63fb895c806f1094016c4d90949008e0628295050e256408780370072254c016803b004a008401180e912aa046c3ad80b50b96231c0ed80db10d61e843e1877483b71a2c32d862b0ce502d64ac89230c7e1b8c37281db0d8e02d413c8749118e0842062c8c712aa0a1c4ac803912a600ec001892312b6102443582370b92039c05f80c5102508c62d68208818b0314118423792b6248c01780270042202c1768236852b00b40118021021e255c4aa82a502350a4e4ac80af049e1baa143c023004200b40878286852312944e884a884b3) (ReplayFast.packedGroup 6 0x353420084eb08bd11f61d4847c89b70ea422f43f389b60fca0bec4e109b605f216fc3a905bd09ae26d826a8793137c1e4417b88f605ea0b7c47b02dd0b8e26f811d05c62f9a0bac47b02e90f5623d83d48243137c090411f89be047a0b6c11d08f6137c0b68ccc800f047426f847b000d05ce26f811d02e508c626f811d0461051608e84df08f6051465340ff823a137c07f450f823a137c1718be082ab137c08e81548213137c08e8108879b002c1e642f587520bd207ac3a901e90f161d483c485df0ea417743f789c20fda1fac4e107e905fe26d817e8303136c67f81808a1b138469544d589c234b2202c5e30bce036a156c87701f1002629d84d5080a0ab4004450b82ce0e0a282c169047914060d481ab01a513ee0128bd48337066c2c3868f09f513fe26c8165026113f633b84fb93e619c227cc4dd034a1292265c865099513d65e38257179113ce4b086c112460d32278c2a104fd13ae6af8d431a8d13a62c084e78e8619ba254cd53099a35520e7cd531aaa22dc45d81ce82d7047426f8155018a05ac19a8b64894f13140cb835b894e274c254435986b20d6c4b5424592b6091412182c5030a0ba41a844e598f2256c64d8c9d09a30c8c64083cb98ca31b20e9cc9719320c8c63283ae828302c41e1826109a5002e26f83cb02822d8c0e984d1001505060a0800a83a7074c5a844e19a4a10ac69344df962e18ec58c44db9a06340443c895289a736f40a944d18242047a258c19709ae12c2267c2b7040911a626b8468899b22fc45e80e688ab11544ac44cb8b7a0aba264c9e7007112fe06480c3070d12ce0d082a504b5128e463863904210b5616a84a0833f1f1406187c280b3255c02c895709c605a40cf813089430bac16440c181920304406449f86ca039224dc5350a0512663458633026a278c33b4497896625aa238c2a108e1125634580e683bb2ddc0ee8b7883072f1c3808bc882132b34084411d8306164408e449398da3202248cb770d4a2de209cc6330e8604e2244cd53117e35520e9cb7703a62de2056c0ad12b10e465ce8ba48173255c4ac863f072202e4132448792ae256431f839701720e42242cbc70e0a2f22055c03901560aba241c1fd03fe034a240c1f103e6034a23fccb5197911f66a1822507f2352c6ae845e88f730ac3c18c2c815b172440780ad07250d4e1a980da874f33546744093814a024c1d3447999d233e223bc317087111d61528471834209da236c4d7095d084e151821288d734ec230cd4b1ab9040608080e488bf0bd417780b107860574130817888bb1bcc073445b8cb6197c06d44598d5619b222bc4d90875115637985c907250afe4a985890f8a10dc05189e5057d114e2d8834088a309dc4d1827c889f256431f86f1072d11363bf80958f8602543e5428192ba070c0df85bb0501112625e8296888f25840fa84458a2a0d0a221c95d0efe246c15744418b1a231c3e1443d92a621c42c689530b7a1d0c1c6443b8342129221cc1a109ba1292210c737084110de0518095071510d6050866c884718dc45f88a488431974395402d831e00b2048c5830121107e0c980d2883b199433180da8823050c207c1650705031e45680c7114d10363ba838e812f025c4a94333883a0cca205c9610a2a07ec16344098a1e140a1dfc8871112036a1ddc4bb082604da1dccd351a8905f66948d0502f90ede6708cf2876b32e466943b3997233321d8cc93194d001e0038c7c875f31a463e42f198d2320a0bdc17b05e10eb65e68be087572f345f3417382e62eda185cba1176d0bce5d08bbc82d705ac5c942e796aa2dba07fc0ff16d10b965aa8b6885c30b841df8ce285c305b41dd8cce82db05b41dc8cba82db05141db8ca8828b05141858c94828b001c1798c7e800f0b840a2816d000e30ca170c2e118d505161728145076a2fe2172c2e307662f8a171c23107622f3a118c173075e2ee20b9c173075a2e8a0b9c16b07562e520b5c15502e62dfa0aac0ff02d62daa07fc15501fe2d5a019c00f001a03a402b81e5006504a607585c7046104260848ae902520b9c57e4155821205541718aea81eb03d417243c581ea0f1217ac2f5078910066a88d6287fb353c6b143fb9aa235821fccd4f1ac10fde6978d4087eb34bc69f43f399fa06021f8ccdb19dd0fbe66c8cee87d7336467643e9995e331a1f3ccb119890f8e6448c9e87bb322c65043d582ee31d2099cbed02650f4e5f7813287a32f145ec43cf978a2f6a1e6cb9b1759002e0058b8a8797002c5c441098796042455f43cb95762b520a9cdb702a505e66da815282e336dc6dd415d9b6a36ea08fc11f16e5050608f8b708017047c0058b74824305045ac411f879605740bc81710242047c59143cb82822d721e4c14116b5054e6dc8152816336ac05842e59b360b921e2cd9905c90cbe6cb832e8787365419740f59ae203d217acd6f01e90bbe6b582f485bf359c16f41819a1606020bfcd0902fd09ae683826b05de344a135c26b1a3d0efe66583bb996e0ee665283b799220c2e63d82f385c2319a0bbcc3902ed05d661b817482df30d40b742f1986205b2170c00705e20bcc61782e1187d0bce1798c4c85e30bc462d413397fe04ca0abcbfd02ad052e5fd814a82f72fdc0a24007876a05ec0038bf506163012003c00718250ed65ef83b397960ec65da83af973e))) (q (q (ReplayFast.packedGroup 6 0x552084c0df021103162cd80c4879b166c1e6400b8b36002c5cd8bae8163146c05842618a3609822d1cca3195516862cd8b988b3f166c5cb445d994632b21aac871088501360268354878b1bc422e4041808200ca089c09b022505162cd8ca301be31e40a241418a360f140a0459d804a2ec2266c46901de13322b2cbd3173a0c2a1d5c3ab0295056e4b089090ac904f60ad813d0705146e6d284bf1b4d0c0e5e0830284af146c4ad425384ae094c072459b971a07dc5c744fb92b22ecc5df84fa8b3332343e98c8e839714946a54039839600e22cbc2a30aaa09f220fc199083d16561d6817a8b230acc048438f871e036a1a4c95b09ba0c241a4457b856610e44ad4519853608fa277c4ef01bf2adc55c80df12a90a265d38bbb051113de27f8c84849b0614126835889df2b9408444ed81d6036a24fc49f12b1042e14581f502150f961ed83e4899717a404844c782962f445f2406180c2039225ec4cb12b9052e26a814a82f713540bd415789aa055a1e9c4d507a504ce26a8132800f1354003414589aa051224fc2a104ed076e3d181da891b104c25e84aa88d716340cf438d92a621c42c6838c87cf31b4643848707ba32b41f38cc107d633541f98ce907f2158423584da890f321c272439197aa0c0c1908390881709ec146840a88d3123424780e48173256405c89eb090d0d4e5bb86ab16f10a260128bd0848334c469b41bb891e11a2034cc8d191e023c24f405588da269405a404580020dec1208957008a254c02a82b512ba16cc22d895d10c2241c27588c70efe146409182db051101564ad8067032e02d2022c95b00ce01a41a9804501fa02d2022c37b0482255c4a9895d10ca241c27585190376256c27784ed09ee0194033806900aa11b426b84c7024618d431d85210336128402281850b0a2552290c52112b91466345895d0d1e15ec24a4385800a039a0ddc37b12ba01a427784f70376254c43285bd070a20740d9895b0482255c033846d016a131c26280fd092a18e40914469891a146202ac46909ae0154239456f8436085c25080970719148629081c289d7257440c856e86a713140cb829680f301d403c865b0c5e19041a94247813613aa120c06700d210e44ad4239848e09044b5416192b2090c0b082388b0b256c1a8898501f5160e35c86bb01b515fe64682b7191d13565f984a117e1047e26a811f0afa2db208fc11f170915f65bb8b7916ca26b45b14353877e0d4a2bdc5b90385028605080e680c7085403182168af30d944ad457783d610a428541d78a6a075a2bac96103121112236c42508d915ce4ad805b08060d221a0c5b306810a36146827a8ae31a2c31a867480bb01744aa456f8efa0e1a1f2c3e512d50fde3ba844081c3109c21480e087a3037425943cf978e094c5e4427984f2265413f438b87a20f3c5e38bc9177e2ecc4dd8bb081530e2c054838c87eb25841a289ff069506060c083f682df06041fa414b829605ba26ac11f170d0fde26a83f682ef135469e417582ea11ec0bb8c768abb05d463944ff82ea31c20bfccfb02fd0386070855c8993037c4aa44bf925214f44ac44b981be2552250c74912a5070606f895480a7014c0e0431386260dd416a41e38a6a078a245c92312b214f42824411833a13fa0c5c18b08210bf629a82fc885b0c54250440f885a12e2167cd531aaa0b3c24540c98852103a061c0c312ba032426484be85cf0f24173456d8b6608262e58208822f255404d81168ab7156c4ac456b8b1a084446344e1927213822b4c923068d159e213842901a5159635b83448ac717ac3aa86c10841128621384a08ac333e40bf455f851e0a144b5455d81c6034a2adc2a30369147e359851e8ab3100c1eb455790ca21522aac0d501b2034a2a9c77f08810fce1f983f48aa30a6c11c43c7878e0c7c4ae450d99ca09ae2868cf504d5153e45b8d548a9b218418c454b824e2552275c01d002a2564151804e892b1a3c24a43c799ba0f1c66f44d395ee2bd4093895488f334c469b8d4d08020bd405884d304c20f0c27582ee81f3245407c436d99aa11e40bf436986d20db44b543b7876e05f22a4c4e102371e8c08d452392ae0684291439592b217243828393872627d41ca454792a617b455c8ae502110bde2f285b10d620bda2a2c58d0e9219ba022c215008a086a2a1c95917620c845dd8bd089cf1634273446b89aa11aa2a0c85913da2142265c90d099514fe49189588537090c14d453986ee145428142f78b960d02154c2a905ed12e61bd82d1060a128224bc4b9092d0c0e5eb830317622eea29bc9530e8614a219bc2d7066d14ce06c83548a5b060c24280e68917122c4b5452992a621ac2c6838a8a4f2194429452589aa34ea291c4dd026114862dc80e6881f0674207451f924623e228dc05b04c5091616b824512a9126e4ab849b00a7256c4ab805309ba043c018822a8a33133400180e48a2f221c206423992b208f44c682388a27016c4aa41c792ae071c4c181c889c317ac43588528937016c0e0440d8f421032205c119072d079e15581308223254c2c681e6807f045401f811083c714f41a341e196ee2de40f081e301c9017e10a805f043104fe09f815b07050e664b083990866102c15d439992c214541d2839903f20622205c18908150bb6176895a88bf144424d438792ba13241c343a98752) (ReplayFast.packedGroup 6 0xe3205dc7d70c1d026e15c80bb01a225844a9895500b6219412a82a504ae0d241ae835712c2241c267895902d20bac14d80f9110e077c0fb8223047e03a404e809b01a6067421585ee83bf133c4ac8961068e07a424540f992c20d141a581f7091503462128438819b0d5c1ae824a817b16dc2ba40bb92a621c439b877f0572255402d81df118e1dfc4a988710b1a1f0415c84dd017610944a98871118e1dfc2c6873709ba100c12b8605083a177c0c784a48177254c43887370b1a0a1c46380f90efe152408885eb0a52198c31785b90aae033433c887d082e034405e82b712da244405d41df92c2241c12a84cf0502256407e865d03bd10764a985eb01510d9e14d836704710d96317811a857324e44b084250875094620e850884970944125427f85da0ae2047c5bf04fe0d9404782530b290ce61558338887710ec18482b30aa6254a21dc4dd08750a662448593095102ce1598861053102864a9838d0b1a14a42dc80b30ce2067c050455390e2154a308c8c9095d17be09f82e901c9177e05985de8ad3258448385ee8417231c3178889041508de491823705562562267c9610d8215a20ecc1d901c90a062c68871120e231c2f087c10176133a12ac2d7080608b205dc635114a02ec33c417d87aa05f20efc2ab03bd093646484ae834b0a040df824c833b06940ce425184aa094407245098c5e19ba0fcc4250a11062e0fc818a8c1f1f6c4b6454f8a9e354a306c11b088102963e080a50ce508d64ac853502d208d2282c9590a6a1412305c8610236215a304c2ed1015181e46584ae8c0b03f4252419d833a034a300cbd102ad17fe37982d28bf313bc2fc45fd99360fa2190c59506420e220b9c38902e60c842ca45f985ce170a2fbc77f0f9917d620d844881df01a4077857e8be717cc29045cf92b631e419185ce8be71de41c345f18516120413c45ef877e0fd20a9c52d0006094a058c0b102a5113e4ac87550d5a113a29cc1ef0a7104b60968af682ff33940bf418383060b722f6c55d1909179e673817e8ba7174c2bf444f92b218fc378844e84cb27ac13245e383260f0a2ebc5b90bad0a5657b829515e917862dc881d0ff111160c984448bbf0adc3e0427f98f2256c63783af1902319419185be8217065c085899504fd05e61608907068505760ae8178889f09944f5844e845f0b844ea822e8b9b27541a145c7860e15622e0c10905c916be64d859a8b4733241d9422f86ee08ba1dccd391a8e357c17780f502ba0ee40bc44f1831a13c22d0cc8519360fa41f585a08a1314ac28445a19902166c2df8cd50b8d144e69c8d471abe0bbc07a80b102a60ee613082df1ab2356c1128d31077111e663283ae88bb00840694401973a2e9417985cc87a7335c67443af85e2168c63c83ae87132e7411885950b3a05ea126c9e90711092e126824b06b1013e00e809b009d0d06043807f0a4106ee2f183408323064428941419aa606ec6aa407b82ee11e46a582251aba10040a0407980f61b0c03c417587a605d2099c13302e90f561e983d482e304cc1ea40b1816205c20aec0b102b90fa622e83e88b3f1174661459b88ba330208fc11f0b41055e5f581568b232e0c2cf454b8bd21642289c1eb0b81135626a895c8a1f16bc4ae44cb8972166a20bc95b05ae144c0874411885612b219bc403066d0d561aa895c86531e8c2654313882e0c4a144c41112ad0656144854280830654020417d97d22f940ab817c82570b04194411580a204ac08a42bd81120af2040c0d70132020207cc87501f105ee287817a822725542a581128bbb1d54356872a8bb72f441d542e3999233420a5c2e3029517662f285e901b509fe14581f504fd11861fc84608baf20741c445d5818a0bca2d1cc990b4504be57b812b15e9010606c8040825b2bd4096812e8ba703c403443ad875a05ea003c2dd000d17460bb8d4a875b0cbc1d645cf990216fa2e6c543004a2f422e3cce9197a158466881810a1a04722e2cbe902ad11a66a984691aa9170e5c0859e8b83050c28545bf992e168a2ddc2e5018916de0fc81fb01a505f627f814b02f915960628ba6865f03141854261865e09821b2cc8d06ca323a0e9c1d30b45135648384d488f7094c002852c83c32ddc5bc81e101de11ea2a1cba71762150c5dd85648b6b2f940a54081810201f20a0c2ef028104be097896a89b70fe4292846188c2136a2d7c77f120e02aa266cd53099a35521d8c68b0c6a19ca003c007028a0ec42d6c32318c9142628483a48b570ebc1d845a9813603922d3c2a301ba09da1a0c6bf0681169634785870ce1166e2f5821312a9137e5b184df12ad0d062e5834089bf03fc26f4593837e16e415843558b7a0d5228dc1f90785137e19a80c483a731e44ad8c6f1902074a26ac77f055d11f6275852088f71a6434f80e6888b050c2bb43e78a7a14d41a54253978e094c5e443c382860e0a1d4c59301cd0b864b083770889013607780e6804300840264241878609820becca30a360f9a08ec51b02ee0ea423e824081bf328c06f859b09aa05f423d811d09be0b8467944798a3611e20b5c59b01be05aa26dc51b09b50ec665183b085c7037c2cd82e287d3328c1f44271994609c20b6cca301be166c26a816c800f037c2cd800682e7037c2cd81728463037c2cd823081ff037c07f450f81be166c287415581be)) (q (ReplayFast.packedGroup 6 0xfac66a83f319d2158408e826b19ca33440e98cbc8143231c091407781ba2552030c06109ae256a030c961084a018410380350b9a256a030c961084a097c25284ad1192257443084b90566256c18a89550aaa09e44ca80ed0942254c09280a1071a163432f85b30406036a026c353009900ee39e89310559009e13a82730c4201dc4ac802712aa03544a9895b027613740b185cc804f254c01d895700ee2564013862104ea09cc4aa80d512c218a429a895d074a2194160847d07220644143895a808716cc08d403b9272254c3108275038221ac4ad8319007500ae4ac81690056141411a804300c1025663c855d190a0f7427282710b3633541f883f307f233a42b085251a96357417780f502ba098416f8d591a8e34dc1358ce50c363342049c24712b101de067895b00ee25744a988650376009c3108275038218c414b88c90126256c3108275052e01dc4ae895310ca281c0988105052e23243198094826301dc4ae891b04e6188416081c112b625544a9886504ea189406a802704ce06fc1588097042a086c3938130843718ec14b88c9016a0cf439b81430a15024e23e8105089a15ec08d877f0b12255c3e086410cce024a082c4c501360e444ab40cf84ea18840ed895a80ef256c4aa80d50c4209d426b80770552173203bc4d712aa254c06a80dd043609cc31085a3019e009c13a826d03820a5c25285cd020a172c2e484d7052e097c25285cd11920acc076886b10a61c9c03b83f701b5041646482b3060218ac435810512c2214c1c187270e2a18ec28d850a80ef0acc03b82db0a960a243bd83a88437086c4ad893904460d3a0edc4d703b5099618b80b4844724e413a81c1016a0c644358952843709cc310862883b70c5c252413b852e17cc26e83830446122c31d8737035e15aa067c0cf027625720e6c63b028619ba09dc95b0d8225843918275038204c62a680b4819f1b0435e86bf0e46188413982e10a92254a013c95b0c46188413a827304da0704133895501ba036406a80268173255c059c05b0261009e4a9895910d6076c318802712b2076c3188297119218cc42987270e2a24e417f849d067a02cc02d813102ca04ec1b081af039902ce4ab844f0c7e0d8413287010435009e4ae863d12a6189c3bf886b052e23244ac87270e2a24cc49b82ff05660cf405980a1082e21ec1e1810504ca009c0b280cf017118f6319885285ff129421c82ff017118ce15984d7094918c638d875510a6255c159843883b71c8c0ed8852843725842ba85150286086a098c95702ca138c09846238c46254a316c58d0cd911fe18f847e8c53258429a82688c47256c31082750382188c31484d70949188e311862104e6258429a82688c4f0a5c464825f098a1374313462b89ae1294314c86b12720c62311c95d12b6188413a84d7094a097c31146278a12255a312c9611272153401d46238566154a310c95501b203542b3461f884e155230dcc6d0c35187631c86788c37173c65e41838306337a101c8710405139e463863909cd142e2c6866e828f051c2854619918e229230ac0fd0949184e50287c48147028c073460f997a174c2df4605803a007c4ad8309030a0ba42fbc4d70b09053e31d814f042110261bb84088947163425145f3867a10e224dc49b12b5175e08f84ef0791173619e84a4809b1244026816682bf008c001810080c301840af80e48b7704643aa827a8b3b16744b0415b877e056a2dcc8c9052d168e25f892304d116761df89090689164e50287c88ae70c5c02a454184d6168c67342c792c21734163453d90e2163446385f689f30c6c27c453989b21094256442988521292245c2ab00b607320e4c5350391105e20b87ca890b00942428958807300e44ae41c98392258222fc95d10e217ca0d2c1a512b90e8e0f7845e85331094245408f811e256a11bc29912b907ee11b895680fb07ec03e40b3862e02ca0fcc1f912c108be1178960872f175c4ae434181160d02095c515025509a64b0826907450e4e1c9895884cb256413283968203040466e4019803200540b34519894a269425744bb897612ba284c73706c113ce0ce803683c703c401141c98a7a078c505834c80c307240158060899f140425244b18c76050c108447389421cdc13e446f88e62684237448b8a6a14e2080ccdf078e040221dc4950ce510764ad831709ba15ca202c62d09cd00fe4aa840300b600fa144c0ed0512036c202809180ba024220bc9e10f8d00ae0e4802b02610eae1a7896087231cdc32e819a86c319742b8435d8a3225621abc96112720d3e2678a0b09e50d2e484834e80f7364403d434980fe020c15b433985ae100c2a042b996c6255c5a883350b750a1e19e80b484ff09fc4064183904220a44b6416d82e6060c2ca40df82da0edc06f8281863e32d212ac0970221092e673826a847f02a424a404b82c20b12018c031009508f64ad8161047303940c282e90b0905261b082388073052401c422392ae137402d833883db2e9427d8bc1072107762c688c70cf107664b08511082a0d0a0bdcbb302f501f60068189011201f20b3cb7716f20cd44ab81dd03b1052e4ac80d303da059c11e407b9a8601ea062c4ef07922db42e182e5018a10045ce8231029616741d541df898a12c207cc58b09f9026e04d82b90a9a17ac4a9409b8136104c21c40d18b66) (ReplayFast.packedGroup 6 0xfee0ae824185de09020bbc17707f5105e0bb8d4c882b335c67543ef99aa0fba1c5ccd519d5002e005838a85eb364417a42419b220902203cd9305e90d9e6c98240863b0c744ac40bd817a2582133c5e508a505261b3895c827704ec0a4416b84ce05aa111c0fd0445051e20c814687930f244ad426784c6099a200c08302bd01fe03f85be87e3162c22c43e98b1610d21d4c5cb10150e1603f80ee86a71a9431643498b6e032406942b189220d4c1c241a586920ac20b9caf70c2e2bd2043cbb112b2074c2df83a902e6021c1f44083979206945e3401f803e0074034407f80fe020c2bf408d811602342bf4017802a005c0344385870a059a178cc6508f20bc415843e989a6174a1eec5611b26136a190c8c90a71063e07e818f06410e765d9839d12b10b4e1e282d2879b057c1db42d385a6039a1d4c5bf03a616641d442ff92b60c5c17f43c98bda0ae21e1c49105b90d3e636834e873b15941ce43ad89a601a21d4c2dd02e50d3e144834e85f3109417c43218c720c82027c959002a013a1d1c959176600941d6426b84d634da15cc5af09a20ae21cecbbb004a131a1cdcb9d05f90766298852b12d5064e2e7847881f3231c2b8849501f2039a008c011001e064c0ec415b82b625821c6c853056601544ad436b8b920e4a0b2c16902ca25640c4835686bb25642d4835c86cf21c426a43639aa622ec6aa406980d2256a156c34905590d3e15c834998f23202199c17b0b550cc620984d7061212ea190c8c70a150c76174846708ca1542131c2630b8616442be80a28617123c1354301865e176a17fc955080625544ad8957007e126a17ec5d5098e09cc16dc02505b509ae135815f19c906564ab82a503290bce08d824685370624172414982920dac14d414982920d9a173c26f09f50b0e4ad833d0586034a07bc0f7104e208c07342e58a6a07bc10342e18e86128a16fc0a3065d0b6e5d8832e859b163443587c4821304242e185910afa170215ecb51066a17e2098c3cd026104ce005826f071613ec09942b9993a166a158cc9d0b3d0ab664e83e88157157405542898aba321a13ac4ff0155055e5e9815684e72f4c2da411f823e2ea2137c11f1755002e08f800a82d705ac179426d82d60c2a133c16b174d098e27782e684c313bc1e4410982120b9a0ebc1d712c107ae49c8562805700ac4ac41e383c6255a0a3c1eb028d08fe20a83a281af035c11f402181b20c440d58020849310ac22b4131871604c2099c5c5026504c6098813284630d7c1a8417b846205ea123c86b0bd6214a11fc379057901f6008807c82f70c840bd4235879e057a015c957054208040d0802a82fb05f44b042238856097a054c9530b1a02a210dc4b90bd609da103c51504071094281407792ae016c2718076818f039c31c8909077e031a0f3c09b12ad02ce4ab82a50166096a0f1c05b04550766199844883af248c110834c83a314fc166402b92ae256426c802a8383035415e41bb880603741bb83d6835b0c3c25341a58e0209244ac419592ae016c29141918546135c203853b0661062e4b081ef03a1060e184805482fb1094314416398f2256c05583e30b5a13fa09dc363029100b6215802c80d7256c20e83170806016c035826280c3255c5b1833500c104c60f685c4824308fc338411d92b21094015410589be0c2a080c39d07360852059c95701661552077c1e3020101b62c084fc8057255c17e81d700da00aa076c18319b9033e217818a81570f7463c8c84814713bc17240a1898a12aa03bc95702d2079a033c613063901865b685c2807b04bc23d402980522584030826f035610940d4857480532584212802904be135c4ad402992c20184033837b007a12e4212895b0b7202d414382b30052081c4aa8279094217c44a9886b0ad611042c685290c6a1dec05480a30f89019e4b08425088e01860678d310142018401e850100ca019c4b085d70016065c19a81a116c62d440908b6d0b862eac1c580770a8e0ae45d3830317ba17140ba895d084a09bc678831f199206b46598d651a86364c4ad8c7909ae11b430380ef176214d423783a5058203b407a84ff190a0f74055868f0692323c2d08c6d0b6a100431c812312a502ae6988ba7060625741c5831f196621843bf80ab12ba21843bf8423034902ae0558401020903be4ad84d718f204845b685c312ba0c7c6598d43032a16d42ae8c8507ba1394138859b07d633541f98ce90ac214942308d531aaa122424780ef0b4231b4632832d0b0a2552082c4a902f903d61968c6481db256c26b858512a9033e0508061007a1404032806712c2175c0058197066a06845b18b5102422db42e18bab071601dc2a382b9174e0c0c5ee85c502ea25742128cf1063e33240d68cb31aca364c4ad8c7909ae0eec2368c65087e21843bf84ff08de32144ac8bb10a860f742da827118da13941f585a10b363234647859919aa0d24674852d0ac2060408e826b19ca334465e81d30b2a0c2c5ce81a508861b5424c40a180c209bc0ec8061032e0cd40d08b6316a204845b685c300ee151c15c8ba704de07445d882c70582150c4ac85d717560c0c005838b199206b46c98bdd0b8a16d42ae817512ba35944a9886509d60d0424a80a112ba254c2758acd1a6233c418f833516c62d44659863505ba2b940b98c6f190e121c1ee83e90b36)))) (q (q (q (ReplayFast.packedGroup 6 0xacc01b40a592b602944a98063016e231c2c68955015e255c172804506fa1404143814f096215da10cc37d099d082e2b782190c7610720e2c501028f155410940a592b635944ac895300c634c44aa80af12ae051c6328acd04c22e740f0811f16a2098c0f683d517ba171413a8bb1021231b414482ad15ca25544ac8cf112a6255c5b1833500f2021423c82f119920ad41f78c79196a0fcc08b8cbd076a0ecc20a85e7049634dc20b80a5087d051e03c8042816f25741058042815f254c43588c70b1a068426e805b054a12cc0a7821b01b2035405482bb0af60b340cf843701ce18d405b80af049e0dc410881c4814b0edc077816680c7018c4aa814712a621ac20d88c70b1a0684152857b014a053c10d87c5033e228c21b80a90c5a039c35281e312b5051e4aa841b00c6231c4a9858d10d615ec0d08441029e228c10840a590d615ec3e1406380c625644ad895712a602944ab895b05aa2552052c8c70b1a03f41d8886b028e2574021877f120e0fec31780a485ab254c43588c70b1a053c10888a30f860acc26b8290829f128439b827880c7254c4ab895b064e25540a7831700f2010c0dd83d90836102418b8511062611b429585310a02112c24b808900c50a764a9886b118e163407c81210bd204a20a7c95312ae01e40218327035606a40c4829d0a6a254c4ab8079064e06ac0d4895b0086062414e84bf083621ac463858d01fa144416a850101d6022408d860d029e0fdc0cf88a301b619cc039849511d60e5215ac5530ada046a021c95d056a010c2a9432792ae256c4aa895303d621ac463858d04f2128410888a30f860acc12c416b973a16fc0c9801f011a05aa182c555096507460fb81e903ea0742158c1a707be0f5a045cacd017a134c5ce8b5104c62e9417e830501160ac2182cb9d159a2d441318ba512a602f41e182fc807b028c5ce8263174a2eec01e4069850a01a207dc95b05d60c1407d41e583ca11720ecc1f506ee076211cc23912b505ae02683a2817b2e745a88263174a05ac0aa84c709ea2e7417e84c7090a0ac200bc017070901fe05e807f080d09b66328c7912b6337466f83c7078220ac19942538b7e064c00f808d009a0e220b3cc6518f2256c5ce83b719ba337c1e383c11056059c2e983f901bd023e63c82730926023a01ec32f007904265ce8ae502122e945dd8955159a0c9c2638273000a094c097826c85b72e742ea82da864f04245d28acd12a62eec2638273010610d214dc4dd09660a4418a8554818b214c0c382b3009500f65728955159a254c2ed803d018908fe176838e83c3047c0054127879207842d74075875e16fc03a83270711045e572812712a901d66328c6d1902045a039c07500e617a40174147828e08fc14d837d03560a1a1aec3350baa0bf42ed8bdd065e07ac5d9425b8cba03f412d419998de0a2415680bd0b9e11e208ac1e901ae14042d3401d803a045407240bd834a0d72008c961083617d4008819901790d761f78423075211fc1d34359862e0e041bf84ce822f045c23c4127810a001a08bc5bf075a05ea00ec955024e045a003cb9d159a254c2d5801d011a03c41e7800681a3254c2f280d0864f03c404682dc824b07a41518124829f085c19384a1029d01a61478358803b2e742d5801f002e01a4129801c857316bc15c801f002e094c26342df96c60b7c4ab401d89a6051200dc959054607a400d801d012626841ae433382ce174c19943018bfa0ab419183ca83c32e7400f8017011a094c0f08300810b2e7456680a3065e02144a94157973a2b340308ba51776098408f81ed12a618040ab803d02090b6e30082db02ad01ee18f850d00f50b7e5a8833505bd10a6438850f01f110862f58939084110660d4842881c706ac071825a828f06a40a3403d82e600f21fdc1bf08bd0f4e14f827c82db04bc0bd408582da02141e943cd874e15840c083b3076e334428683119a72105c6a184430a250c3669c8417087d08962868224846b08d4286422585ea1744698822508310bd669b8417088609ac1fd4241851607a415184450aaa09f20bbc4a7032e0c4418685f081df04bc0b980ee82bb15840c0850d0ba205dc1fe822505ea34c40ae826b048107660ec82068773350c1f783b30ac2060412581770ba2354c6aa84890772123c1e644439a860ff221fcd43077110d616e826c825301e4094441d89420842203c3ef196a0ea42118cbd074e16fc00b80ee825304a406d43f9810608d21e9cb9d0b2a00f40bd43a999920fbc668841508450186130806082ef15840c081770ba20bd46ae824102b90e2e4b08923068d0b3e6a182cf071500fe4aa82a5007d02e615280b882ff248c1d4416f99a20f4c0bf816f083902c617a80b087730ff41dc41c58d4a0712177ccdd078e0bba1b3cd4319920f241d38561030232f466883670a1a34c42e8822507f10d9e6648d4319a210542b081cb07fa09ac1b343f987f2110a135cd431aba357c6a98d550912351c247826a87170fe421a40b1848202c21b3c407087d0b5618a82d485df0d3c63683ef19020fcc1fc840702ba0d9c1778d5d039615841d3838b19be3344415860e87bb0fac1d383f307b9110e2038d5d087f10fc0ae441987fa10621fdc2f507f510fe1778366886b0bd40e580b11aba0902217c3a708470fcc2b0841d87f2072c20cc2f51aba) (ReplayFast.packedGroup 6 0x9e44aa40a580e615a2045c07519a20292007ccb504e60d3c00883f31a8631e4047800f197a354c6aa807519a2123c0af8561044900665728955003205b2007c4f7196a31b41a7800e805b254c01682e1011604944aa408b800a25844a9802d05c224244ac82f70d66248c0ea842b077e256c018c0e9032e135c25283150be22552016c95b12a6255c03f802d00ee2552016c95310d6001401687430b1a022c463863912c2255c03f890912b21acc49181d508560efc2bd85e9057e067c4aa803105a500b6002895312ae02dc4b0895700fe2424359892303aa00b418a89550172030a05bc959051613c2052c56105e901fe0d1818d09cd01560708470806f34c465f807519a2158417a850d0502021a007cc8100fd001602a8953000a03fc05283551272003c0be844e801f254c00280a501fe0154212835512721ccc4ab818f0c6e14e401b832112aa02dc1be80d112b6003c19e40d192ae13640c481650192071c0d78352816f14541a1405592b600144a98355014a03fc49c842504d212fc0be89590d5a040406882e113de21ac3998055056602dc073877b088104064a9800506aa029407f8939084a09a425f817d13de21ac3998957031e00dc19082b3057e04044ad89570e66063c01b82b306422564356842506aa21ac27c81890552115423580e68203001407f80a51272254c1aa8515058d00c614b88c90526084433681190062255a07fc0ff000a254c2c6874305c2139c463863912ae03f4336886b12aa11d415284c901b20354054853705760fa42bd819f01ce1a940f1895a81ff042c4aa40a5814a256a068c9590b921bcc1c940cf8a0e14ac10140c38aaa0a9422840a5800a02944a98955087a13242f5847512ae042c17040a581a2030c4a980a5000a033c1708197099621ac18c80b4819f255c26e895305420684067811c81a3030c0be895c816f02dc4a940cf92120bdc28f8073077d030e4aa80cf000a030c4a9810b05c1033e061895712a6029443580cf0566255423a84c910a5033e4ab81a10169030e4ac800512a602942f587330186177433382f705e5030e4a980a512ae068412382b3006d029600280a512a615cc17040b78b120afc21b8592815f16343a1895905ee18541268135080a169408d819f078a0dac07340a592ae06844ab895501ba0a9417f408b92a616c410f4087876a150203ac2e30829004666483ee800b0044002857312b501966328c6d19022e74566807512a500464a9801112ba00144ad80550566154a008c00500ca254c43585eb011607e42128d6515ca25546788c65159a09845ce81e1023e14540be8269058e33244ac8bb10a620dec1be895b18f2004420f82871a620a5c06785e3027a050c25b84c312ae2d8c030815708c604b45d281ed02ea09d46a18d5301fe04145dd8087196a0a2c080408798ca13dc1388127010e0f7420085da811724e41c6408798ca0d3c17783dc80df1a2c31a865d03b901ae4aa828b004e0cfa032c00502162552031c73710d6231c2c682510c1900c602d86a50455008e01187d901d900164a980310e6e0014463858d10d617ac08880a900c6257428a84250c520b1c134895906f60df425f895b00ca21ac39b88c70b1a14241c88211041e039c317819f017e046c053880c80cb255c27984f9033a0acc19e831906920b340cf82a9039a10dc073871d0525018e4a987370aa6014c0f3895a8063001446389530b1a00c44ae85530efe21c4159895b0f82018c21284d708ae0d6430a8957058e05e44aa82b312ba21c43bf88c70b1a03742ac812b072e030c2d98495023618bc339406399e2254c018895d10e2231c2c6877f0f82256c2a982b3000a2554057895716c60cd402984a1029e03f40d483b100c6165c1cb82b7031601942fb406392a600c44ae8c7918ca2f745728b51159a028c0458c6d1902256c6598261173a047c13181ed0b8a13dc5d285d5057207841ea827504e23594002808719920c7c1f7836680a7231c4a9858d01a20d94108403192b600141178030807f319404781a48063254c4358515000a231c2c68955015e255c029803106f60df428084cb0426051c06c8433073200fc0a784b0807f00fc2b7405392aa1454002895300a6053c0d581a903120b1a029cc6504c22e740f0811f16a2098c0f683d517ba171413a8ba512aa02bc5b180a312ae0cd417e8c6d05120ab4664895915ca2ec404282f107de064c4a98cf10a2a359400288c70b1a084431a8c79084a0b1c26b837b06fa133c28082b3067a154c09f8cb502be0d9a01fc227070500c628a8343038210c421981c4800b231c4a9858d00a61cdc002895d0efe21c4483850f12b61f04061809b12ae197407c4005800a0a64029800512b2256c4a9895508060c5c01381eb12ae0654035825703420a9401f803103c5014e0318953016e001414c8955000a0f444ab895900f2256c18b81bb07b20f84201895304ca11b407e805300de017626b8351021e0bb4175805d0a2e140419484ec80a70ddc28a82030a6214ac06e81d9003b157c1e9400580c6254c05b80a50496256c4a985eb0e6e14a412a89390a2a255419b82470566014c49c89530bd6255419b886b0e6e02a429488c70b1a14241c8820b004e0a8c0738243000a0072029c9570556016c0d0811300a5092e4a9895903d6255c49c81a1048e)) (q (ReplayFast.packedGroup 6 0x2e940f68bbb0b8a09d427b800f18ca254c00281f703e607d44b081e912b200dc49181f1067a25540118c7917ba09845ce811f002e01840f685c509ee07840b8827517622e945dd84d719e2010c49a892f1aca21ac48388fb196a09c415c8011003e065c07e850105be0004175858d118e01e404785850bb232f404680750e82158405d81810f82227c003401f98f201845d28bbb04c2047c0f685c509ee32d415c81e102e209d4138801109ae0cf46b2825906b61294698856707e6015c299800703720b7a007c1d50856221c44485190c2a17343088d430bb22d4416f85010b1a0ad40518273011e332417583b1196a007c1808cbd07de003c2c2807519a234c4046815d112e1d040ac80ec80872584073834c804725540028953006e07dc0fa81f303d225644b0892303e20cf443584d7008607d44b081f103e6100c0fb84d70046037419e886b03d225644d88907120223ec505895d069a24d4422884b00ba140424082c30b7603a402b858d05da05fc056810f00ce036c15b80bb0c821be42054043868e0754425842b03b61464280804300bb037c3c18440806f256c002895703e607c44aa85f3084e0c1200bc5f3084e0c12003cd31011e32f46648017011633440418234800b00140038357006d00fe4b089090d6e24e4435807302b608b41a3880904cd00de003803712b2065c03540238002008c28b403b87d605ba01bc953000a25840038037007617ac43583910b1a1cdc08888c700de1974058820f09fa04843bd80bf00c61f0436580a70f9e10843ab8229123e203201dc957000e00140d0895b12aa01dc4ac8356806f2404462803a802f31e46648595011e32f400b402d8b62027c0de81b480470bb416140079992254c002802d016e02c402e800712b202cc19a8b9d16a2098c5d2808116c6028c2ea8c6517ba2ec416f808f12c201e415a8cb5197a231c1cd8c6d04c2047c0f685c518f213dc01f892312b607840b882750602255467884d710d6163401182b30f46046c110812901d60824053803701fa14041d882eb0b0a0adc3e0877b092a048c449889d03a900de4b0895912460e4c6b2895b09ae2f740a78291049e34c4007402392a6001401680b7016235944b0804300ea256c5ee8c6504c22e740f08171023e2d4413181ed0b8a09d463c84f7066a2e94051839b060200446788561030201e415a8cb5124621ac463858d059a11040cf810515ca045c3a08747029e021c1d9803701fa0c3449a83b100460eda003c955054631e4632802d17ba02dc0598335173a2b345a88263174a02045b180a3073631b4640895b04c207840b8811f03da171413a84f70602254c00289610086017467884d7016221ac463858d1992001c03c82b5196a007c03282b30f46046c0948d6501aa03ac2f2820901fa14041d882eb0afe16142df808d197a180c03a8cd115ca2bdc061406598ca2f7401680b7173a2b345a88263174a098408f81ed0b8a31e427b808116c6028c4a98007000a25840598079056a32d400f8cc912aa0a8c4ad81e102e209d419a839b0602010c02e8cf110d6231c2c682cd033e02f457280fd00ca0ec465e82dd00ea33446b280c2806f01d42b08181159a254c668807b196a0f3404383b301de059c188400799922554016802518f231945ee80b701660cd45ce8b5104c62e940408b6301460e6c6368c8112b609840f08171023e07b42e2827509ee0c044a9800512c2010c02e8cf117660e8c0b582f1002203241598d6515ca001c01b8cbf01de01d46688d4302b9035620c82770c3e1292064c95b17ba31945668261005a2e740f08171023e02dc5a8826303da171413a8c7909ee0cd45d280a307360c044a9800512c2010c63683a305e20044640816b17660a8c678886b118e16342a982cd033e32d45728cbd000e01d404383b30ac2060405e80fd07620b740b38d65061902f64a9886b118e16340a7821b042202a421b8232810302cc4aa808112b502ce4aa89570342256c0598315084e10e2058c8c70eea0b62040c1a1016e231c4a9858d0966053c06a80d90422159c31d80c90be500de4ad8c65159a09845ce81e102e2047c5a8826303da171413a8c7909ee02f41808c6d1902094c0d28011066a0e246b288c712a616340a28cbf00ea33442b08181002e096407e83b1006d01764ad831709ae00144b0802d016e231c4a980b112ae1064021895502022564491805d0f46212c3d080f880bb00144b0802d016e254c463810112b201e44ad840301ba0c5c435858d059a11041fb819f0f06037c08284a1029e11cc0d580fd00ba1404153829f034e0dbc2bc80810112156407283e100be14741b44105918e254c2c6896104220a74449889d08b61b140ea410192b6100c06e831709ae0a8c0c8811504fa096c1758375085a0a3c2a283510ab20e841cf863b0276085a021c86b118e16344ae80430a1e0344317865b103210ea07fc92301f3075c11080e794160d1a06fc375085902c61e88954811b231c4a9858d0152177c3bd80f8806f00dc4b08c65159a254c438831f120e1dfc2f0850d0afe037c1864037996a021c1d981670619005e6688d31006e022c2d580170a19013666880b0803f0d3c2d7839b003e023402640b1802201d41f9856103960ff413580b081a325744838324818700446a1815d04da0ee205bc1970516) (ReplayFast.packedGroup 6 0x1e4198856d0efe046c29e800506be0062002ccc917ba098400089610026129c5a8826304de00145ce81ed0b8a04c45d280a3073602ac6788d311aca24d4497895310ca241c4918d4310ae00942698173025e08e426680f103320b74042853d17621f4406580c1052a1b7c07b40259a622f74566826104c609bc5ce81ed0b8a2e94051839b026202ac00989611aca24bc4a988651a860e240cc81cf0e8214f405484370951008608d860b0ff60b5c28b820508b6024406d40198bd216141df823e801b00044b080130612129c00b833517ba2b341308b5104c609bc26b8005173a07b42e28131174a254c00883311a62359449a892f120e212c427895515ca0f445b180a3073602ac00c840301ba0c2426b8419006a0ac400681ab00ae00cc024832b0409006665984eb04e231e430283c9199200641c484d305ba03c40a84019863e254c4328961120e0d046598d4303a632f401d83630a9e12a43bf853d00721d0421b40178002255c0038954802332d45ee8d4300022b341308953004233c46b283310612135c69884a716a2098c137800b12aa001c4ab8b63066a028c2b283030b8a05d40028b9d073602ac1388cc9003e31e41e4801115ca00641c484d301de11a4217400592c2248c00089530c720094002842b002d001e1848439084e001a002c96112461acc17b8004804b2584359834a80432574000830707be255406e84030ab20dd41bc850106b6076c2b3805700660cac102401f996a09c463c83c907de0fcc0e98199197a354c6aa848919a20c2c045401784461844274401392b6254c012801712aa21944b080010612135c0168959054600fc009842b110e222425785d9098a155c293818703d209142ad8053065a1284102810704f9004e4a98025002e2554000860518f200b44ac8191007e0a8c5d989610662241c69884d7061235941918ae510ca33c418f8bdd159a09841a283e703ee004c5a882bd066a0b9c09985c507c600840128961120e0d140fb802d12b20f9c00b801e80432e740848161009e01342f682c5018a04bc2fe83ff09920554664827d07460fac142828f18de074c1f982cf034a0db200fc95312aa000430289590546135c184886502c2013c02680c5030a008402884c901f609f400f820d013a052a009c001005a25644aa8309002500b6012896112a6005c2b680a4802f256c0128961002e241c0008953060e06b426b8419005a255c4aa80dd080600c406e8001060e254c201886512ae135c20c81ad12c2241c1c583f503ee1b1421582230ad204dc46380e90b0212d426082b1076213ac1a08521092a066c09184a108e618ec449829f054e0e1c157881f012e087410a80cd00e208144b583e5020603ca018c95903d20a8c071825b08e60ac42758428805b0c1c4b084770342092407083f503a2127a00bc95b12c2009401b895912aa0a8c4a98865121a16f40188017035a000200bc7430c7207a42d3801701fa12f40d983410eee1254036802c806300040188956804b0004012833112b500fe4ab81690329009602a803f19e232d45ee8d430002098402d895b18f20c8c4aa82a300b22e740f48025023e359418484d700260af40f68131174a17141f18271008200044aa895b0612135c01f89611246010c362804712a501065d98bbb098e0f240208cbd03a6165416f81a101a9016602d805905c2254a02cc95b00020c24253404d812608f2020cd3119920132009c4d70082065c12080a10026159a016c96100b224243a186390b0616740f4802d04cd016e02a895702d2256c0ca895480b303fc4b0405592a6258401f89591246010c362895b09ae25540008309008f01cc1df895312c2248c02186c30d8a256c0008073118e163408d886b03ae0ce4206877505da08c43e6403f92aa03744ae800107be0c3c4ad84030b8e135c01a837908321404069835b00ae00cc1958204802f00040d689530e860c3c06e83df0b8e00d41bc8016806f258449186b3008500d616880de80630c3c4b08457049224241a281f70d6601544ac40238612077a00bc4d70832005a00fc95903d208ec106827c802f012428080d31192015c299858f0421003e34785870c39001e0d082fb06090006000895a800b258448483bf03a9000600081f50009000600081e9000900060008959002e254c4b08007000a07dc491800f10d6135c20980af06360c542404007800e003c4a98957034225540028195008e2584209857b09c20a6a00bc00f032e001426b848d06360c54240400f92a6001c0008005001e0b844aa803f002e07f40ff833d032e135c1ad85cd084e159c2aa8057051a06dc2994017800a07dc000896112a60b84484895905ee248c0ea842b00620efa007c95712a60004003807f12c2242400281f712aa01dc152895903c6003c4ab803f00fe0a940f1805b017213744b0890903ee07ec0ea842b082217cc0d8803504f5003e2c688c70c721d0c31683f10d4a0b4c3bd814d0c31001e26b895312c200044848317000a07dc00382e10a3210ac0ea892303d22562003c96103ee255c23b842b084e075429f89b500b2120a000c00503ea0004002835703d22562000c95b12a600140fb81f303ea25840f48959006e248c0f8833d12aa008c63c8cf1008624d44978d6510d62ec41308b9d03c231945ee8171023e005c26b8b6300c2))) (q (q (ReplayFast.packedGroup 5 0x34169401192ba21944838d550a9e0d8c0e7889900720abc49a85fb0aad001e4ad80010612135c002842512ba254c0088865030604dc12f86151192068448d8743000e255a008c95b00020c2426b8005084a35944ae831f199231e40018cb31a862b341308953173a047c0f0801512b6000418484d7000a10944ae8953002615cc04d81370c2a255c464835903ea21940bc8010802b33c443283bb030604dc12f86151a622d444648263174a07b40d0895716c60cd405182db02ea058c13883eb002a0cd41308b9d023e2d4413181ed174a028c16d895d12a6219418f8cc9196600146a18011072207d41608237074a0f7429a83c9176200f200acbdd07360f241b383dd03a608dc0b98ae502f5004e0fa81f901ba109426b813706b212d408685c70a620f6c00e83e480231cdc0cd836108f90026212802280072564002800904020a8c29a895d0002254c0bb8425005600440048005084a00ac4ac895d040200040bb8535012605844a9890712b613ac18484d7118e106430a886506821254091863508fa000c0cd80e509420ba42cb804505960b22008c029074a11cc12d82c10336219423e88c70ae100264ad895d013600244ab895312ba219400289590a6a10941c888c70a1211f40f782c1120e0e92004c00503060002002c00512c224e44aa8953000a17ac000825d06ae25644ad86050022001400489530bd6258436486cb005d00460e4801303d20cdc025400980122574002801112ae026c4ad401192c200244ae8907000a254c2758011035a0002008c7370cba10a2004c95b000a00444aa895901ae002420184d7000200d4187802703d20a8c00985010506005400c852f00d2005a00cc95903d2135c0268000802f0d44102831d00ae17bc06940158a02135c187841903c900461d58004801f1acc3788138800b00144ad400d8e86003a003c95d0b7a04d42d281c2800b00144aa801317ba098400089610612129c5a8826305ce17144ac803f066a0a8c26b81e901aa06845b180a3073a00445ce83a3026602ac0038953001a219448383311aca350c00a81410efe178200accc919e234c40cc4013802a006a008c00500020c24253895912aa00fc1708952801b00044aa8cc917ba00141308309094e2d4413182e70b8a04cc4ac803f066a0a8c26b81e901aa06845b180a3073a02ac0038cf1066234c46b28d43001a00044aa80050612129c4ac803f05c2254a006cb9d0746007a003c0050002258418484a712b2255401f82a309ae07a406a81ab01fa10644a980dd080611cc158895d120e13ac21440058002258418484d7002e0cd40088955000e2d8c4a98ae5001a) (ReplayFast.packedGroup 3 0xdca006c00d12ad003e0d485010aaa01f2006c0050002068417c400b80060014212800112b6111c207830909ae0862003c37d0381000e002800112a62574001895b084a135c1848007026e097c30a88c90342241c4ab84eb00161acc3a18639001e0032005c26112b60014000800703062d44131826f12ba135c212825f0342255c19a8b6301461594181800b0c0a254c00183bb120e13ac0a98079026e232469883090c2a359418f8cc91966350c5ce82db02ea00444ad80050002135c212813706b2037419d85c6802333c4432856d06ba0d0424a81230c6a11f40cd87410e8e004404a80f5029203442fd8020801b)) (q (ReplayFast.packedGroup 2 0x1acc3a1863905ee242410883bb0c2a17fc2c38581026a031a007c95b00020c240028009084a135c303800d0016000c491840f0a2a07d409b80b5099e185425a800f06fa022404f8099040e033c2988605002600044a980f100be1284034855f0b4a09fc1f683bd0021004e0c282c50b0a0b5c3044011837e) (ReplayFast.packedGroup 1 0x955000a0004001800912b210944ad840f0612135c00384ce8013003400080050016256c00484d7061210944a98607001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x46008846000000020004000000004000880004000000820000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x46008846000000020004000000004000880004000000820000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x46008846000000020004000000004000880004000000820000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 59, 86, 103, 107, 122, 158, 173, 205, 206, 210, 215, 219, 229, 230, 234] 0x46008846000000020004000000004000880004000000820000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j7.mp hpred)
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
