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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2e1858305057d025604a85c112b914de4ab816909b20c02299c58b0d1e19da131c80b04c6203a297c95912461b8a294c16908d1149e48688f08a371a8435384a08a270a340fa827c8a0b07144ab44f3925e2414466894089cf23cc4b044d381220a3407944cd884a132e29a84f8899321ec43e896c898f14e449489588943206425044bf90c621744b644a386fe0e0415f426d84da1fcc250c81d0589127629a85370dd1125e08e811f058512564dc86da8927247448684fe88eb256411f89a1047509b64ae87ef04da1fca231c37906ea0afa230c3f5010e03ba22fc37d06f60afa22cc4030812215222bc35706ba0b0a22acdcf1bbd0d1e1a38c2888a70d1c6134451868e3092227c3471845111e1a38c2085e30bc45a0444185e22cfa21fc2f1167910ee1788b3a88730bc459c416d82da2cca211c16d166110860b68b2e883305b4596440f82da2caa17bc2f71629103617b8b1288030bdc58843ed85ee2c3a1f2c2f716190f860058b0487b70ccc55943d986662ac21d4c333155d0e8e1998aac87430604548430d861a2a021cfc30d14fd0c4e1898a72867f0c4c53842f994c60cfc17c8a5487330cfc528439592a21e220b7c94f02dd054e4a581528147253c0514049929601221c7c309095d0e1e34586330ce901d603a82be870b0b2c2da85aa86ab04544aa4347983a000460f43438dde1bc437986f5058a0c663ea87d912d90c060e0895685ff021c03e42fb8cea277c33942f796120b3c585416d964e2ca40b5c16b0c8605b44ac416b82d6255a17acb1713362c62179cb43168a068e0d1866112ad0bc659a82d9166d041e57b8af5132e2b3a005c00b15ca2bca005c343020e0ccc55a82fd154e0c6454b830d150e0bd417982f705f60bfc178800b1bba376c50b400b80162892178c2f114650bfe17f8a3c85f70bec52542f785ee296a179c2f314d50bd61808a78820f0ccc17e8181061a0c4c5648acb156e2ae45598aa3154a2a645498a8114e6041c17c82f514a629545278a4303062902083ca6314ba041c4aa434386660bf40c08adf15c22b3c1a08ac515662a945488a8913162a2a1a0cacf156e264c55c433f867e28fc1638a40867f0bd4521433395520b4c55542fd83020c6454a418186660cfc17e82f905ea29945338a5f14a629545278a430302290219fc31314e90cce1868a8286330c64189830114ed0c661868a84862729b40018a6e861b29ec1658a7c86030bcc17e8a6885e70bdc1798a5885ef0bec17b8a4885f70bfc17d8a3a85ff0bfc1808ddb1bb22852180c00b14450bfe1788a3085fb0bcc17c8a5685e70bdc1798a4685ef0bec17b8a3885f70bec17e8dd91bae284a17ec00b14410bee1788a2e85f30bcc17a8a4485e70bdc1798a3685ef0bdc17c8dd71baa284217cc00b143d0bde1788a2c85eb0bcc51a82f505ee374c6e88a0c85ef002c50d42f585e228a2179c2f305ea37546e98a0e85eb002c50e42f394560bc64a78a268017252c50c40098012277400542ef8012276c00542e38012276400542e18012275c00542df801227340054007801226f40054005800a25f400342d9800a25ec00342d3800a25e40034003800a25dc0034001800225d400142cf800225cc00142cb800225c400142c7800225bc00142c592a225344b442c3929e252c4b342c1929a25444b242bf9296253c4b142bd8016252400442bb8016251c00442b99286002a15bc93d00150abe468800a851f220400542858f3e001a13ac79d000d09ce3cd800684df1e64003426d8f2e001a134c795000d099e3c9800684c71e4400342338f1e001a118c78d000d08b63b28002844f1d7400542258cae001a10fc655000d083632880068417192c00341e38c92001a0f0c6270005077e311800283b7187c00141d78bc2001a0eac5db000d07262ec8006838f173c00341bb8b52000a0dbc5a7000506c62d28002835b168c001419f8b32001a0cdc597000d06462ca8006831715e400141878aee000a0c2c5730005060e2b88002830315bc001417f800e15b4002417d800e15ac002417b800e15a40024179800e159c0024177800e15940024175800e158c002415d8006158400041558006157c000415180061574000414b8006156c00041458006156400041398006155c00041378012155400541358a920022099c547001104c62a28008825f150c004412d881e0022095c301000904a617f8004824f0bf4002410985f20012080c2f7000903a617a800481b70bcc00240c785e2001205dc2ef000902e61638000816f0b1400040b585860002059c2bb001102c615c8008815f061c00240ad83060012055c181000902a60bf8004812f05f4002407f82f6001203dc179000901e60bb800480ef05d4002407582720002039c135000101c605d800480db02e4002406b816e0012034c0b50009019e059800480cb02c40024063815e0012030c0ad0009017e055800480b302a4002404180e6000201dc06d000900e60358004806f019c002403180ca0012017c063000900b602f8004805700bc0004029805a0002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x150e1658542801300242b442b185520ac235ac9611212221c47844cd899a25822b3c26f04ea0ea42b343858bde1ad41c2476184f2269c13e4115822a046205ec2d301791a0e34189568d131a244ab44ff89fe258227cc4f912c11bae37589588dcf1b9c4ac46e98dd22562372c6e512b1001e00387608d0b1a144ab46878d0e255a1d6c3ad12b91d96000876c8ec70b8c496454f85de153a3afc7f512b91d763f8895c82df05ac0b740a1813e253c05042c980020b223adc7f312b9168600185a08eaf0b7c4424749859e04ea1d5c3ab12b90ebe1d7895c87630ec44ae43b5876a2572208c2df08210ece1d9895c8cb30b6432c4733859601f2274c2c700650c0e002830283130b640c442e185c213a20e1c1c312ad01be001806e8c530b3c31442398472256211dc23b12b108de11b8958847b08f44ac434b8696256a38ec2ef12810d4e1a9895a86930d244ad470b91e6258237fc00912891bf647789608df323dc4b046f791ea2582376c8f112c1044e0898954822304444aa44fb89f625822a9c2cb0b55121e004855289031204243896a88031a444618672875328243e3431388020ea457f8107160225545728ae915a60c4c55b80df15710ea657283a88dc707a4370c2a305051b7e66e85c119bd1b7618a831b057d1b664ab819d02c60c0236bc8511412215236acb770d262de2369c0090aa5045e08b89548da300e416146458c8a29821d4c3a915d9188e3118da28d8f188c6d0461f8c3e2a320e2c1c515391aa64ae877f10e61fba353c219133a087234dc95d07d61a663bf87f68cc332341af8c8e8caf2f1c37b8bc88cab337440f8cde8ca72f1c37e8bc88ca321ac2e688530f460b02327c8c70f95193618e831710a5192e60182a9180119265ea8bd7178e2f245dd89bb1765191e37189588af703bc4c780ec89bf0bac23944cb89be256a1f0c16908e10f6626c83c1895a271c25243a19036205c4b6434f899625821a0c0f7130203ca199c5850f850aa6154895485fb0a4413c42f78412081c15f42f5832e09e2178c63b0bb106061e0881f12b905b61a7895a81f70b1c2bd40e5991a0dbc647400b85ea191c178816d061a2c9417b83d90742002c0c082fd06662c14583834101f62adc57a8a8901c903ee5488aa507c22adc57a8a9901f625521f0cab315422ac45638adb15ca2bba1d0c3a115820f840838ad687b30f8408383d915b62bc40058b068c8f0bcc5a742f596c22d7c32382f516a1191e1868b2108461104206c2f316990c36206864707522bc418683d915b9191e58183a915ca2bb21d4c30d15b22b5c1a0831385f22af2186c2f907422b0a17cc3a90c8e192418683130c8a0be2324c61f151d191e0e28a9e8c8b255452e805d14bd190e6078007182118f66248005189518ae62b831d18b1189e687887f1a1918966ba88c91ae5188e6cf85171b3918866df82ef1b810f6e6e380091b910f661d08ac707b6071417e8aa287430f64310861f074118860e28aa08c3f2a240498a8a88b7256c61e82ed187508d611a895884b32f1c12c8bc8838b2a6404f8a9a838323dc4b0407992ae070403c81c4883b107416a845a8c3b21ac2c687a10f85186e3be87f68c33161c33b423184ce08c445245018a2e235c28044859aa612146aa423f847e25621c7c4d7071d13f627e89608c2f256c22b82c300a2150230ac0570691145e485851712c107b60f581ed057d184e25a84c112d5052612181490439184624b82c3008a03e2307c51d048e0862306c1ed00f910ce23d847d0585033606480cd057d10c62198431057d180e25b84c312d517ee4ad834f06a626144aa45f98fa61f7416245f792ba1dfc43089070bcd0c7618e895a8267001409a8133060517d64ae87f3140e1fd22f6c07b015e11ba2f3c7ef12b9178e287841b0a05178611a823b00f6177e12282c28bbb024407745db90ae27bc42c45d9842e261c10d45d7895a2724253405d80ba256a08dc11b058a001424b45d58d521a9c4b6456d92ae256c2b684dd0aba0d240e080c700f20b0a2e9c9230a6e25622e8c6bf0d7a173e3d082c08b9b1e8442945c58bca214a2e1c6ff0df225b22e0c82b104a0b121a6c34d12b516fe5be8b928b6f2f1c1248bc8823304644aa45ad884a16a626b84a48b4f1fdc4ae45a5884a136425245a3902627ac408459f8b5a150a2cec62f0c51166e25289d10951158626b85608b33361c1708d888b2f26d413c45958556046a2c7c11b12a9162616287790fed04564aa898d0229160e4798a0111ed027e04f89548af332bc66245779a320b7c68d456b9b5215aa2bac955054a04522b9c9cb09fd15c637689588adf106c27d456d92b613741a645578aae36ca2b5c5571b6115a649a89448a8b10542a2456784de09d43e0456584f626c413b4563846208cc3e04561882612922afc95b09ae0d3a2a2c9610a6a15120b9c4e502e515764ab84dd0a09156e346869112d915666a9847f1aa9155e6d682e31b5d155636586c90581098e4ac852f1246098c37481e30589029636286c30581006600c80a48aa3080413b41cb8396255a2a5c66f13ee19b22a2c96103de15122a4c77f120e229a136c26d12b9151e3ba87c28a8b144427f45438d8a17942d5454192b60d444e2834c86a30d444ad453f8d82258204fc09f0b9a256229cc2a50501028e4ac85cd0145) (ReplayFast.packedGroup 6 0x75c4ac497188da2714238496f8c661a9433a49699a6e351a4b3c70505891a7e5bb869f16f125965ce8ba492c7053c10a495f8a22140a4a9c11f12a925462da8798929f2f1c3828bc883c71ba40f18646929b169c0ea85e692970a7c1538476929307f40ff82be928f07c40f982be928b026c05e494398561e0c61644799a020c8468141d78b92203c0eb86e888ef11e423b49418efe22c237ac6ef0de924fe4f187c8812b02542de80ee927b18a4160493b92aa0a9408846f58dea25b2496ccd519d124ae6748cf8924b172c160491d854a068413b491989ae12ba487c4a1101d15461518550833719bc0cd8674921727c433849059a96357247fc181058523f640486270aae1e4c206856b088111de23b896a91ef1bcc16248f58cb6197c16048f3974a2eea478c5b50aa523be26c889e91d716ec3fc48e38de6172437448df80020bda46ec5b10aa5236e453820d115d15fe2bf80fa91b3256431f86f10dd5235e112820b0dd523563bf819f8f86067c3e5458992ba09b425085bb0b11234e25082c50ef21d7a468c197119f12f42eb48c392c207d445dc51509f522de4ae877f1236179a456c58d118e1f0a44fc1a1094922760d084dd094922664ae82c5094216ec3af48978e6e19a2449c95d0b7621d2442c639119622b2067c95d12361aa2065c0cb019e0afa31bc637117e2292441c7310cd3197439546678cd2199c16042a185420a0a440c5a512ad198e3328663058121fe2c280fa90f325742da891b10e915a6331856890eb25743bf879484df22b413788a690bb1dd43b2484188561094417c9090dd920b628a85170dd9209614b85dc8407081410182be90230214077442f885e10b415f41d1839e074416143f981220eb2190c3f910e6257218fc31f06420afa3ccc88711120b023cac95d10c2179a279c4bb08260e3a177c86905de1d14279479181ee2624078444f9a523414227478f99c233ca3c6ccb919a51e2e65c8ccc8f13324c6534781873e31f23b7cc6918f9190e6348c828c57190c315476d979a2f82325cbcd17cd18f62078bb68c4b2e845db462197422ef21f2c3e51725116e5aa8b6e85e70bcc5b4444796aa2da220cc4190c96325220cc39f0c7a31fa1cfc45b073e10642238c3288b7116c635439f8b3e0e7c3c78bf88b3f15343c68be28a9b10e43c48bce8873103c3c08bb8881f103c3b78ba2881f0f943b68b9487cb0c2c21c8b7e86170bcc2078b6a85ff0b2c009845f05fd0bce1f282f316ad00ce007800d058e015c185803289cb0b2c2e3859e88171d14177886f119a24644a042b592761e2a025c2b500950f3620583cc814f102c05341e789ca079a0abc4e502ad09762a6825c85f30be43cc433f85f22ba419f862515f90f9617c83e50c422baa311c7910c4516662cc879490131e443ca48079a9e358a3ffcd511ac11fde6a78d608feb34bc6a047f39a5e34fa3f8ccfd08a51fbe66c8cee8fdb336c67647eb99b233b23f4ccaf198d1f8e6448c9e8fbf322c65047d9887e31d21a3cbed068d1f565f783468f6b2f145ec47a597862f623cfcbc517b51e765cd8bac8017002c5c5479b80162e223cccae907c90be63cc82f9157d1e6655d8ad487b736dc1ed44419b6a0f6a211cdb71b7510366da8dba861b0c345b94399861a2dc2005c30d00162dd2189c39916b10c363cc840d0882108c189830d16451e661cc8b5c8f2f0e645ad43db9b720f6a2abcdab0aad188e6cd86228f2b366431146c79b2e1b1a3c9cd950d8d16666b885988f2335bc2cc46459ada1912313cd6b0c89187e6b3861e88a7342c22944519a1211422bbcd070aee189c68945778aee347a325cc7b0c7b116c633443f987210fa21dcc370875108661a84208c5730c420c445b888e18ac31e8c2f08b630fa31ec63d189918ae3158c5a868f2ffc1a343ed97fa0fb21d1cbfb0745190e5fb839e888f1e3c223864317ea192c60246438c86304a3c7cbdf0f1b2f2c3c4cbb50f032e7c3b7cb910edb2dec21ccb67081f0bcc5a943e595f60cfa179c62505e610e42078b1b15f20f92179c2f3168d1896573862195762b420e2ca4f0389115652681c487b711541ed86211b890f6e1ed8dcc88ab115431286211b8518961ed8dca8b3316646c286251af516662cc8d8e8c8b19146c186251af119162cc8d8c8c3f187c6c086251aed187e2cc8d8a88a7114c3138d1688a715dc691445188a2189c68a44518aee3482227c44f0c4e3442227c5771a3910fe21f844f08b6311a227c63d18a910fe3158c62887710ec21f845b188910fe31e8c52887718ac6304421884210ec22d8c42887718f462844218c56317a20cc4190842116c62044218c7a313a20cc62b18b90d1e1a384190c96303220cc64318350fb622983ed0c96302a1f6c64318310e8e22883a30c9630221d1c643182d0e7e227839f0c96301a1cfc64318290e661cc843f06262c7c210439985e62d2a19fc33f087610641f68b1c867f0bcc5a441c58746071430f839f067e0e64322476b9afa132c6bf4769911218c435c862888132554204895a8237255404f85c9023517862f0895880eb12a425781ab00e91836165809d0c1904ee167819d02c604ea17ec19705f91a6e1f1869a8b570b2c2d785aa80fb0b2c042807c8c331a3c30c4767859602fc04e807c8b3b03740fe82a303520a0a2b4c2cf0b39))) (q (ReplayFast.packedGroup 6 0x2a4649186f6951f109c21482be951b1adc3764a8b885210ac2138425057e25841638907014a1c2a544c90712c12a1e3cc870a950b17ac3aa86c1112d2a0e2138998950333e42284a7f8a7a1be253bc6410d5e29da07ac03f01e929f6217899894f7190453b4a7981a203e253bc6310c5129d602b8118930708044c14a7383ea29c6146821893231acc2b640ed81ea26440764a6f88060f5a070c0e10e65036606a80d9057d29b63bf88ac94d711e43f94a698b2203da1b6c5df04710da61b4836d12d50f1e1e3865512b9045e4aa8117130a163a02cc05900c20862533c08b0681283e6728577941e33d42bb4a6590c219322bac95500b615d2034c06900e20862032c06500d608622f0c0230036256415185e092f71a3c4bd46bd8d7e1af41604a63843e0b124a2c0230042006c2ef8944878f33741e38cde922b245438e492b99aa1e3e495845086db32341b68c8e86d3323c646836912b50db61b6895a889f1e3c2274a2b9456173e3d185ce947b255c0d08a3c94c325642e4870514bf1ba44fa86e694bb11f40b0897094b717942d886b114a1296609382c284370854033821a94af25645d8865717762f424a2c4971289177e12185de87e30d641f84a558186134a074c46901d211c2529c635114d14be4ac85cb0d8a14ba528c5cb0aa5293e5e38bc90ca61c1c4b64a4786f60b441828998862306ac0068311007e291a526c1210246120424b497d897225f2324cbd70c922ec45dd45cd90c227342e682c0949707a43074a4988121b5a523c2bf019a13a2522c65f1487160407d433f867e253c162448b891625aa520c0bf01820afa51fc8771a7528f626e83008e6b1cd4462871c9477173442987a30aa928e604885f687e312d43098a1507e20ffc20849bf937e0ec251bc16712e1263e2dc82c48f2b17c42f782c0822702440498794822304444c78112946b18ec45249898d8215b649188f8876b25741da8989075d014e43688528077255c2b6895b12ae014c26e834d00761572519c051022927ce45e8003058522a645489f3115d28a60228986931b135c4ad45f38bd617cc4a98a28847b221c42e423992b208f44c682389463016c4aa4a2f828628b614b8214945717ac43588528adb016c2b6485d8f422172514c04507ea03d23c3c78708d1289e14d82148e771cec39b80ed008906c61608799036128962f885ef0b9d288e3d08764944317ac2f9895301ed287e15486ea943b0aac180415b82b6064c3a4435586aa017c08842738f96067c13982c4943714f437b4a1981de01940784a1781a2265a054c2150152086250ac121024625aa09fc13f138b056c3a449c38c72232c337456f92c2143c2b742ed85da256a4d1c511130523f628a83ac879f21b420483cf10b11fc63cc885c85e725744d1875c838b270c5b181c5159e0bcc4ab86d50b7d1dae3b588fc8c471dac311447988f21fc2227c9c508f2113a30fc76b0c3d15de23c85768f2f270c3cb462b928618aa1cfc9c3128607141cf8c828843250c210454d938607142a68be68877250c21d47d992861f621ccc9c307310c4e4e18312861b270c1864781838a270c4a187808c7b270c0e2863c8873270c0e28438883307144e189430832329a509c1c513860bca2cfc9c3038a167a508c1c5138615345f043e5938607141f2430b93860714185410793860714083440f938607142078bbc8f3b002c3ce48098ed620222ccc76b0b3119163b586448c4f1dac31347f5938a1fd23f9c9c50fe5114623c845088a711e467f8452941f27146954877938a34b2202c8770e390ab629d84d5080a0ab42434a0d82ce1d22501c1a903560afa30cc5b717a9072e30c85870d1e072a4bfc0f512fe03ca3adc75d14061d6a503c4d902ca0c024fdc109058526a633b81cb93e619c20e1c1c31352072a4fbc4dd034a12924f8c3e7007e03ba4f6cbc704ae2f224f3c95d012214941d549e592c21b0449186fc93c3248c2e4880c8ec30a343b049df8c7618e410e479b8f321e6c16049dd8b021d0c33749db9aa622f46aa49d98546030c13e49d7838a270c18585bf07ca1b545b249d3898a065c253c4a713a612a21acc35906b625aa4e8c45705d20d4a4e7c0910126179a4e6c7a313972184429498781e2261c07a42458116091410e49798a4a25e24e3c6611902319463649c18a2207d42ec46478dca27ec323479b920e1ddc453400b93861e6c4e38b6303a6270400549c78732002a0e9c1d316a12716692842b1a4d270e58b863b16312706189830c91a7234c4ae41958186065440949bd832e12c626b84b0937317e42a049b789ae11a2027c04f006a13a245ec8bf117a0b124dacaf7024a2bd24d8c77b0f9609d445241b18eea229a0c1c1b103060b02069c0d301a2214a471c8e312b1204e02b89a6846709cc1198812934f00f427449a393ce169a4cfc1a1054a15924cec8c70c72152a4cdc2d5133109a63e282690f85266617582c8932f0a440cb827a9327255c345863f0d1124fe49f87ca93170d9416149838a6a140a4c0c68b0c660e1c4f1867692fb12cc4b5497b8d160b124bcc09112c525de5bb81dd16f10cfe5e3870117910be636a8b65088d041e17c8107067d11562c8858d01dd071622a8591038925d66368c808d4b2ddc3528b7892e7354c45f8d54806303cc01880ee83a72ddc0e98b7883af) (q (ReplayFast.packedGroup 6 0x2c4431e443981be2c4421c4a1381be284a2cfc0df1622167a508c0df162228421f2c0df16220f92083c0df020d16fe58885be881f2c4406f840e8f3b2c443ce400b9622002c5cd8bae8aaf2c542ab456b962a15aa596cca319552cae5888b9896532c445cb4b27994632b2026c04d09d123de37888f688332c4465180df18f210620f0c5b71761076e24682d3117906de4ae877f03b60b040db887483b7076c0f088a6964b2f4c5ce86249647241c048895c964318c454d4b1f849e25aa58ec6dd0ac1192e32583a2951b25844848a8c94b3051c56a406d80da00e452c4b1b8b160b1258cc0ad04392bfe3bf8afe962f053c56a4b159b4a24a46d34b1382d624a44b8425384ae094c1614b11971a07dc5c7461992b22ecc5df8618906b20d42d34b0f947e352a586c4bf0b4d1db63b6862a96171e2c2274b098546065c14880c305050c2e06f895515ca26d41854b038eca0b0209dc14702752ae618e889d12b508fe2ef823e956f2c0c06fcab71572037c4aa493d974e2eec49e4b0794fa3212126c457049a0d62582c14d042d2c0e57281069603106c4684aff92ba21842d344a9898a12a257ec1a105412bee14581f505e9046602e811895f30e8c5e88be495ef261c07b886d139d0e8e43b83a28c5721dc31543ed90ee0fb23eac8770fa90d1e43b83468f0321dc3c0441990ee106257ac95d121a179a579c5170df12bc60fa828d1375142e285854e8087010c3c847698c821da2576c425095517463d185d095d7104c25e84aa95d30a2c1504adb9192163413445278a4e258249dc95500b624ea4b2c96112721bf2324cbd50c92195c4b24a1f84f6165c50f47e183aa1f943f0827295ab149410a4a638a2e242410a448d891a123c16149f390da0f9c42946ab96ee1aac5bc493d8b6e2f423f3c48f13e51aee0cd8a630ce913de286854e887b1f9c3f288a483072bb41bd8183017213bc27b895b15aa02d405b8001087a18e22e6c81d038e203a21ec95712ba16d447a849310c22bbc21e868f0b162baa21ec95d0b6a23d42dd85890d16260436789b709ae05ac23986591179060e2768aed09ee2bc456d8ad509de005c00884a306f6257405a80b701720004049828d042a18ec538895b1026135c2d68aef1192068c0c188ed0a9210f423941839192135c31d895715d2060c4748549087a11ca0c1c95510c2030c35d851312b20aa44918a61127a173416081830f4619cc134897a927b24f42974af192b62bb4049837b12ba005c00884a310c22b544ab84f709de13b405a80b70172000449c895509ae2b2c57980b712b6000405c80170022128c1bd84f709da13bc56a895715da2bc405a8813119219744ae88610d12024c5748af5092618b4398819b070e162257ac28d04292bce3ca85cd08b216d41a48051051a086457984d70bbe04a42394af392b21d544db816b0a5d2ba631d8ae9111103966468c8f01ca262a578c0b715df204c4d285ac95db0dec2fb468994021b243ca46878d121a1c02e84cb0691278e33b89e30ce92bae33988c910252ba649e862895cf1cbc39c896c931f263c4ae4ae18d1a1a442644adf800a0b1256dc95b017202d427780b71026135c56d8adf12a927ce24689f295bf0a344ad8acb01860d5c22b832b0652125c04580f895bb127c1a94adb936e135c03fc07f08e52b660618954931f263c136494581162512552c95d10322a9256bc4c5032e175a49ec16b136d05460a281510cb618bc320893c8bc3026c2f04ad5816e02e444e895a95a7091c120896a95a3026c08b46bb81861aea566c9590486058411c4acb92b60d4c4c2816c8d770a8c28946b98d721aec1604ac9991a17e464746338c661bc43458658958f0aa43aa8512958b0a34561c11d14cd14a6271852890ef2fcc14d8bf0861b21dc18689ad16d90c361868b84935b2ddc5bc8b65135a2d8a49ec79912792b0614580dd032e1b8a55fc517120e0ec2059c2150166085a1b2c36512b528360f5842914192af64d7821280a70f8c0294a19851a286255dc0bb01b60eca294c5350a5124663d1857e9177258422f88ba9027109448c41998332204a55ac3f5008e15ea559c95b00b6100c1a44ab180ca01a402c80bc955f034414885978b2e09ea150c1e905412ab632a8ce495570a34066827895531a2c31a867480bb01744aa4aa781220852552c77d05e52a8e14680d104f12a865e3825317912a7e291854e937709e44ca827e8f6b241c4a1479f8f6a1e7c5e38bc9177e2ecc4dd8bb0953b1fec4284a9b9212229a42dc86110b52a6614689ff83ea0a0a4a1c9610dda27fc37c47f5927209e23f9cc8d0fb6323a23cc4790fe9114e22987f48843114c3f943a3874610821ccc399170921de1868b868feb21dc3fa443f90ee34f221dc43b128610fc63b4a83887631ca53ec43b18e1114667d8450925324a429e8958948f037c4aa4a3b81be255250dc01514f928065008a3a8fe305543f84a07851a251c13e43f992ba14941fc49c38a6a286a0adc4c5138504f609e815a90270304409499b833a281a20bc4171335220632e81a31101221625d888487c314d41f042ff801a0bfa3adc315150510b62168a468917354c6aa848509151c7e3ad895c8387070c4ab427783ee068c38f827688b71e5c22d4a978b66150e2e58542952b1ddc3fc46478c8e2562549c90d0ded) (ReplayFast.packedGroup 6 0x2fee19d833d0af52fe6194832b0af52fde18e88610bb52fd65978aa905892fce347867297e324342c442738efe241c5e182730b0a1e64529467795ce19da2eac81b0ba929b64388a6c97df23242574bed86be0d325f5c2e905852fa64ee82c08277255402d82ab0276044404e86dc8df325845f389070f322c0c40286f89563231c31c85488a4f258435b89390a4d07ae2ef8ab1058504ee0f5813a967b25844838b3c97cf231c31788890a912a4649185d305562562437c9610d822a420ecc1d905851c76437871c8bab205c250858b0ba92a4e4b086b71525240e2bb8b4b19c9087e31a88a5043e19e238ec93112061c72199c7a3066502ae055821281d703ac0544537855614da59dc5cf04e52c7e46484ae8d0316242508b1e833b06940ce425582d61a04180425184aa094416149fd884a2cea17cc2f903a62d5a208c1230821189e6b286268387057c0ec81c28bab175433846e58dca1b9c4fe8958809316440244be58a6214ac3094be3811603da558c08b15612f8610582250dc912a60c784a883f707e40fd86dc97bf0a6c39b80ee87f713041fd42f988b62d5c17c8b2897af030c5eb4ad192aa047456848cb919612ba05dc0bb02020d2a2b6c6c10f3215b25ecc24317b12f6e0d184a4833b067415f4bd9829a17625ebc1a1054a2a625e8cbd107d9094e3808adf04a50c2e567830a979f326c3f44bcd8eda195c5c24bcb970a18f432b876c84bb097412d4bc5919213145e1c77f0f852ef6580895a97731dfc3e64bb78186265a5dac00511ed249e07282d315911a76250869d07411bfe43e89270eb21bfa5d7c4d712b52eb6215870a9747251c5554ba18516251c4dd4b3d8f32250a290c33f0006275a211c52116790f6e21183da925724ac51f4b9f85ee06325cdc9590eaa1ab434b4b99942a033a5b3c64b16ce0e8a5cbc8610b112cce2dd8b32972b253413985a68b5f20742d7871e97273394228418d818606325b4c0c514dd2abe0cb8aae96bf2a0c642476796d22b22285c003094108161028766853b0a74285469792b218fc378869686470c94191857a91d7207447549eb832e0572286c50d16bd15c64f58570932b1e24160420d8c7e1baa0c9c8c9098a12f445788a7041a09ca0a1c193028509fe0cb8afb132a09fa5c8ca471586255236dc6ad11ee1b6a220c517120e13ea206c40d0881179e2d985e68adb24e4483856c935f25fc19089ae8d2f15c44f588d88d2b1a5434b896c96d7275427d418d852206345b54b8f820e111a5c6cc9b16552e2e664878a869f128c1a74b898a2a024410c4b5f8a12285259dc52b1675033e07b80f10f22024c06747698bde1e54333876880df01440374621973a2e943108b5e970f335c6744b85973a10e43b681e10c552c7e4f4875e849b059c11c424b849a092c1ac4259978e2f2412c8b1e9707115c2a04b279aa61f9c6aa4461885a118415f47d581b225520aec1f5154505460ae86c302a10c46008800f062110ee3ea843a868f0d1c21d47d98faa1f622abc3470fb1108e2ab8422881b155c20647e9964e1fa25c0cb2719852cae5938cc087330e64595430d861a2caa1f6cbeb07d92ca65c18b2887e313041f84a0d941a25725a2cb4512b92c261008b089463256c2048a3106992b6e25d8ada9437004450d47b58f6a2582524c40314911fc60a587f08e970a6c3a54033818200ca5bfc10312a904f6214813c9337266c4ab41538c76054a1cac2ed072924f649e8a569467255408f8a3296fb07ec04282148aff164c2bf492b999224aa5bdc29712c52ba628884fa8c1b33a46648cd484370a6c10d408981121832478c5cb11e1020604c808094230634574462b942218aa24cc4991aa52dbe5e8864a8f1f335c3c7493d96de24f22a6ccc919a10e8e2a683a296eb17942f482c084ff0a2c0fa827e92c714444b1449b8fee126a5b9c5bf0c412dc643383f50be92cb664c8b2c96df2d9c5e84b6b854a0a0a5b4c2d901c92d9e32b8bb296c310fc6a54287850e0a0a5afca570b6e2f425aecbe907d92d6e0fa89ba96b3354c2468d5496af2e04594469f8d3e0cfa2e3cc971659046604f81188b57171c2d54b5583f207ec15f49af8b22011c3e14237935e08da24cc4991aa92d4e2df8ba6969f16fc31246c7991a323c3f987d712d915ae363856a969b31bc6404b4b99a22d2664b8b2d197928364838a0c964b275c002833e94af2e9c5d88a5717762c925a3ccd1141d24165f283a28ed716fc5d38bba81030204399459f8b3e18aa24dc9050ed5126624c849b05852d163bf890712992d0e6a981db1aa92d0634586350ce5246650a8116806700fc01944f7807e13a21fdc29907f613da371c0c3051a1b8a3c4c59312311e063c084190f122cfe3308c64967b0fa42a74b3b8a1213fa59cc369166f1dbc3c44b358d5e1ac41604b33903a1c7a088c11112a927d64fa86829663026c16146298c8218a2597c68f0b0e19c2588cb631622255a58ac1f70d820a2c13c4b1194262c422dcc4a10b7217d2588c6d50b7d28363bf85e6931f2a944c74143828628324ebcbc704a62f22026c2d3058900d601a804c8f270a7c4b541c58f2615aa06fc0df1622071243bcb1101be275a3b5cb150ed51e266518788873f2c4406f8877073d153606f8b110a991fa665187e88af3328c2bc478181be2c443c0463d81be)))) (q (q (ReplayFast.packedGroup 6 0x350c5cd892719361fa46b285d71192311c0cf832110c225fc65a802316562d643f68a6b0f9e364c495849a988f256416288f70b92238c24e8c46978314545e04c499252311e491857292a7255414884251476065c4ad85eb033217bc2f887990b5a175c18a84b709860bdc1418573054e0a7c29589530c060fbc2694953942a141c29585f10f3213fa258c309096120a60488828808717ac51d829112a6010a2b7c96105ee15ba04cc79912121bb2041c08301321cca622c96105ee13f254dc8c715351f263e28a050f912846508895517ad284650889590e5225921a8c4bd06a1284651d8a10988721845e1475d862e2bba179c75d05e6024c0774c41851a03ca60fc535082a29724e8c9d1058519662e18658982303144c34a6f81ba29ba11bc3350af508d611b823489eb07dc27a491d8186247432f8956977315dc5c5cb8b19cd13d627a86fc96d70c5c1bb46658cca21fa140ca470e420a0227ec96116d613f2438c8710b1a231c5dc46638cc619ba4ffc28b13fd27de18d89f6981f136421284ac980f10a4252437786ee294a0e6c2ab00b6073229ec5350a7925fe24b897f058525e614b897897fb07a4146824496f329045614ae995d225824a7c5b7129e25624d5c635117e22c21ccc39916ee0c341898b5113562de21e5c95d103e0f2a0f2c9570d260792439c3e710e51be637c895c85cb0b944ad49d9981e256a3d5c7ab0ef21eb45fe453d8a7a25824d1c9d903c10d5e18383568d031a044ae493d83de268a1f2c3e5127908e64ac8161047202bc4b84a919522255a4e5c939139514de29b895697ef1cc46084b918416301a599c31717ed27f64fe8960853b0fdc14e4aff8bd62e422d7c5af12b9297e599895c92232bfc4ae457392c215cc27c48cd94be25622c1c58312c108161be82048ae325642b886ea8e3b233438e470592222572129c70504a5066618d81988d771aec66e42f9983e0be261fc01f0036076261ec0250042076261dc59101dd26961a9802f0691140625289a5095d13ee0fb851711c213ea263c4c70a0112ee25d84ae88a311446728ce70caa32d43c545a98dda10ac2d44ab39566257261cc2d90dbd30de31a82fa8a7b14f44e18a0b0df930d650184a498670a6c39b827c962f11cc4d0846e957b130c54f48ff829e149455e8b168d77337c1e388fe84df09bc35d4c3192f619ca617c95d05ba0fe2559c2d1075927964ad831709ba2aca1aac9550806016c1aa496593ca2582437c96112ca282c437414983ee1b0435b814912b1032e06589f1057d30b639b865d039530ae32e8aa884df18e4484826e847f08fc4ac4c2992c224e44f2c86f14162792613c79912c13096484870a96cf241c5b34205810e0812611c2e90a5130860ba81770bf1307e36a8b5688d31b742d6407f80fe11a260ec4cf09aa2852553c28d0a2a07d4553482983ea14540544821904220a44b64a378a6a28da0f5c959182e00840f54c1b92b6135c17583489833195465a4afd95fa0b0a60bc9590bbe0b0c2ec807704713056022811f01e109ce4ae8861120e231c57f8b4504e5304e4f681d898230a6c048821485cb2b2c1a6805100ae0b0c17282be95a70b0c22b82e915950d861b08ad29813024c0544bc1812228bc5864a9b8c722a6a033c067178125fe046897e961b1b746044a2d945a0b0a335c66b09551f3e484879911f11be61d08b0c8db3255c26e805b0db10d0e37c87cf068526fe4ae89bf075d2f064ae8071137e300217cc79712ae2d945b682f8974b2e9430c8bc10c9130060388067075d24f655b879716da2d5c5d3840f127a07825b3c96112721bb255ac65d1301295e2c688c70cf1294e1f18b6890e721cc1f18b9493b310e45b349c987da1b8c52b462b976618aa4bbc42b08361c2a4b7c08512dd24564aa8ae5136a284a1a8c41309b212b21a5c95b069627241a846778cba156c33b4863863a204c4ad41d996ee2de436a895712ee0762325c28d03d22762310c091052e2ad22dfcacf12aa2b944da8b848747218c48a41e1956e1e5c5b68b57088e16fc3108b9d08720e8c0f0864a937b13144de490f94061b8a454c58b13511c0e0f1890e8df31bd43e8834282771c0c600813b14c9057e4638bc2827717bc2f8813b0e060c5c600842508261be209dcc110e060c5c5fb840909ba0c74184815f027625642f885ef0ad9057e204895500b617c42f7886117ce241c3bf88c70f3223543ca88a914a624fc11e8275058a0bb4169834b06de057c247846e982325545eb8960981f047424b836f17b30ba41a54afd886628b61748472913f2584483889e93172f640f5442389720a64211496f829e28b2338c58d0ce1227e3cc86ec86df0dbc4c54505870e25bc28240c7869a031c1a4425585520952274c0c109d11f5612589de8e071c0c4b08907180221bc4ac889f0852109c14687d515f9227e26e889e981b15e43f54703884a2272296c703058908ee4ac81ef0a5a08ea123c4090806214211dc24704750d5e1f384a316d1092e1ab835d0495302e5aa88ba86cf177c1b38ad283a3063c0e881cc9813066415f4c07844a15c446b46f992c22f9c430877f0b9e1be442c471d8e721c72602c7310c7219d2125c25104951b6e2dd86da98070ccc16049119222206c57f46d985561b62600c95512722f5c4b04bff965e12825fec97b0ce1) (q (ReplayFast.packedGroup 6 0x3ba370c48f18d50d5604886e080772554201895512b6255c1aa803a98e716dc5e94c6b8aee07f4672407992ae016c152807887f30f8c1fc4c4f96ae074c0834941969e074c3124827884e0bac4db482389ae2c5a369c8c712811a764ab82a50da50de62e783788d2b206c34a869c8cdb231c336436b88be2cb21b0c36106d6177a1b3cb5d18950d861b083668823120409484108c2b256c36e8615057d1d8e3b1882710460b12596c53503de2cb2324c7430c912f562238b4e8cdb161433647cb8efe21843e54bd397622d3a0e8c4d903a12eae4ac8bb30b6e2eec5e84107820e2d5c59489ad171d2ea65e68bda974f1e745ea4b8190ee2a143cf84bf18d52cae64e8b2a950732745c047e9993a1fa2262ca8309892d9e5418c8694fb29f42624b3594fa321a1f6cbd307d924165e9890487330e645d44ab787322eaa005c39900150c361868ba8950b0c345d54877861a002a312c8770c49274643b8ba688b72adc22d4797956e1e5a083c10708b51dc646484cb095d153e3b882c0860f0c1c2a749a393a2256a495cc4f12c11d4659a892a87cb0f944d1472b92722a12243c65d0ea21cbc395441f860e121a0a0c41f035205023efc7df12c128d65b38960922f241c51a4735922e1cd249ec155113d233e14c88ce850307dc14044b1828a12c206bc4151279022606b808889eb10ac27a4b9197222562478c6b111e1103e4aa8ae5136a103a638c65d12f62082249c4930b1119b6398866c97ab1e7c5ea45978522165a635cb5d068d2f565ea834698d325645d985b70f492f360838796945f25645d985b7157912fe4ac8bb10cae2af2046c11d011a03e223dc41308f510e621c84be86f321ac2f5885281130de404447bd864203ca041c08305851eb60c1875a8c571eb43de85da83f3024428a81f9145d12fe5e6862a81d7125c07380ea839312fc26485da838f071c0e486e885cb0dbc1724aad8f1a2ab2633c02300360a342ef808b03d21a9a568c95501860a8c5684c6392c2117c4614c6192aa030c5194c5f8b22011c33743bd877a258262eca41092e023407a4b8b996a1e345c54c5b8e4228024cfc0c3133d0f0621583c095ab236c5ca411581222b52017c02f00720452495c2c10c5a24aa596c5150a071094281476f965a31e43b744e1812202a2243c3e716d1101e20384e1090d31663b68c57987e1aac5924c2f92ba0fd46174c55835616b24bfc95700b6138c4bf4c5385d6280a628c2eb0a5114de29b86728c1f02443074c4f9246029437e4663829604e446385850cc5313614d873104f928f618789d28e031c0412489588da7255c02d8a3c8a770a8c26b84070a761b4a1dec4250779312e63c895b098a1f8c59f8a7c988f0d8c1b04c39928e01f22cbc1970b2d06be0d781cc97b7255c5b186d5177d2f565d28b5c850f0a7c14344d5899e13544b545c590d61712588cb110c492f064d282c2943b30e435d4437886e337223dc2e908f62c5a3efc511082a13fa262c7df18f23212223cab7088d12ae26284aa92ff255c0b48a1c8c9f25fc3274bbf96da2d5a579c40312b5219e048821917122bca334c7550cd10bce4ae85a710ce0bca080c909138501b6036849702020eaa51cc09314711e1620a89828ee31e143b88b02957b2efc5ea4a9f916a22e44b646598c6a1a2c32c46338c7e18ca498c96104020ef244ec95501851cf6218889c809b1aac02644058e7a24c42024a358a2e2c8c1d644a989ba0c2425443f387e62a7a455c63b146a282c45545e18bc22562180c30112ad129626b84a495670c5c2d644a5862e12920b2c95700b6255c0b2830189c60c0253dc0c312a90ef64b085350ae50d3e1758aca817b0d3c4b0408f99ba0ef466f406792ba01a40478067017929be4ae80910a2a2aca4e2c95b18f203943f148218c7219e228cc9611272210221bc82119bd10d621a8437042905060a089c480e301c41d543c392ba14641e183aa949b16343374a239252248c27f4a05861219744ab84dd17b527e646388a493931cc44ce448985d217ea241ca4d0906122450a49af834612924bfca050f89254e1538a14925723d4314466d8c72198a29bc9f90cd901564ab81a500aa14da467c3f7157921be011802512b60c2422b82e909ae2b2a394c63b029e152a38cc31d0956135c4ad46e187c61152342c947154519962c2815e8c9316344ce454f88c60f7c53744b18272173c33242f992ae1a3c2c9868485271b7444e403b8076256a13dc6dd09490136352804d03b107fe149854e83fb1b7c00186ba81bf0aa43aa827a8087010c4b080df12b2248c390872910dd037e06f895a813302644b0413d8f322a3206fc29112aa066426b8a3b032e1b840fe81ff12921b7421385008087010c5848954808717c42f785eb12b61c943908a1112ae254c4ac892b084a065c2588955032e2adc5088b630f2e2db417c895917620e645d58bbf0c9226d457280df1392319453e842509361ca438c8a3b0e42255c4a98043084a065c467404380161e7c21d81990522010c3ca85cf00021dd451189470f0a0a0c63c8c850fbe04f404382ff01fe26bc3c8413d961a25fc18b8309062a0c744aa8a3b0dba0b3c3ca877514461e1463c8c850fbe04f24bfc377027912c626284b0925718a453d863b154d126e46485d6827b2f0409e86bb084a25646248cf11a62) (ReplayFast.packedGroup 6 0x1c044b346d18d1618d432e8a568d4b16b44ad41d993da0762320cb5118ca1e0459b8c3d0d4a249a312cb9d16a22ec4312895918b22e1228dc51b07410f7e23183df07ad0c164ac82c10d7a19042b8416d92b60bac182816c8d432b4c4ad41d9929e076225cc74f09710cfe3e8833e8ca72f1c5e48653067e1c1c18c469d9462031c368414592b22ecc2db866f16dd00be4aa8051005e0d3209cc145027217a432846958e562eca33fc5b311a515162a289608cdf2d8c33789568bc3256415181e90042008c2f089a1047d19f65078927169516e62dc82c480cb01942d3467b959a19ea1f6cbd118e60fb233dc5e101c919be5a886d517a919b63cc88f88cc706a460340e38356038c2b2464786f60df450144d99a721362301c60309aa12b231bcd43100d0bd614582f48c3f172c46645e58f2e2f6a2e6c96112461bda2d2c1c50819147e491851e8a73030c29c41d383a6116a2ccc59101d9165615d840c8abb296c5f4452987720efc4b5450592aa03142ca447d8ae2238c23e8b1283a7074c5df44e385760f6a254cd37095110fe21f87fe89b310fc6a644b1947e1ffa254ca3f1a9910de66b8cea885f33543f743e199aa33aa1ecc8770f49002e00587a487ab1e743d243c190ee1e7a1b6c00b0f3d0d863ce879e86a3364440443459b2216620e2cd9103890c066c98808857b364c2cc42bb9b260712147c851051e214a159c0930aa50aae49c896084ab004462e423582f61732101c36d12b107763988c7080ab05d402a406798162582032c8170d29016602c806500cd07463a1861e839f179446e41cd91fa25720e1c1390cd9069e6238360834b0af415d87d70df6170c2fc404f8636013a0cec23512b1063e0d183c0831b052c49e41698be212c20b2cb2b12b5058e22d89d082370a341aa41118af21fb205fc3eb07ce1992041c6df0d4210da03cc1250ead01560be86da808301044ad8055010601544aa82ab12b6016c020807902d213644b086b712121bb415986b5111207443ca809b14920442041c4d902d2063c4aa81cd039e0aac02d8199084a14a46118c5103a202fc101809b161a04440b1834515d901e626c818f1272258425483510b4a020c1808425063a25741f0891b0efe218431b8b9480ab256c4aa804112b230a40cc8b9f031a0c5439e40418e6218e4331842f12b601044ce865d0b16278c349867b0d2219fc33e80550276257408d807912a9046e39a89590d5a1bfc0d08571084a1bd41a188f707b22ae436c405592c21cb435b85ef110501064ad8041185225640d0805480f31094628816909ba08140ce81cc80ab25fc4aa404192b604ec4ae804100aa2552020c079085e069c4ad895912aa016c212813b12ba137444087170e4a0a941ea804080f31cc44ac8a7b118e18e40cd895b12aa016c212813b12ba13740b2895b12b2255439888c70c7219bc2c881a50d5a29ec0cd89e300b6109409d895d09ba0aa40e1899b08be0684149855d0a0a08240ee811b189201e45da825482cb068434e82a509c60594282846902d6046c1048646834b016c0d2831b09d11cb64b086b701311b663bd885f127d0c064b08425077a27dc396405580aa0c02217c93912c225545eb43018db20814217404193360c04088827b02d6027c02086479892191a217c42f18a20afa28fc5cb101512e63be8a1c84df09bc44241ff8972147c1fb81fe989f0c742574b6595ca0c2c5c785eb0cd22d92607c00b18d12db646b88a496172b3c48a404d809a1db239ac9330e690a76261829c95bf2b3c5e546ab996a2c2a0ecc6a50d560762434cbc90e022f1a012c025004603923bec17502ee2b220bfc17d02fe2b223a7c01b003a0392159c9610dee210449480e8814f029c15941d995be076239ec2090e791cd643487348e5b314410146ef89421df417940078e5a1d3c377800681072324607407980f2020a3a4c76f197906be5b68c4e82c7058c0d7874898eb1adc4b04b7397662dcc4ac4bab96a6195c5e84b5396a62eaa05ec961084a02f2636ccb517192eee2e38a82882f0c5420b403b92b60c5c01d4437886e1b7a595cb5f16550f1666e83c519bd1b9663686e496e72d4c5dd46a396a62dca21bc6a3086d1b965b386e487b310941ec461f8c72295a2b5c56b1aca187a635c86d07c6216254ac9071529262e288898a96572e344e38b2a97772eec417c5b715f115de417857697e314c4295896a9153231c554897b11520b1223dc4d708f52f8e08e8be295bb256c184832d15b923f604888fc97172fc44ae413d827a25825abc34101ee1ef42c88bc287ab0c7420483d510a10f4618e886d07a2214a25fc4bf173a2e9259acc6d16692cc64bd82c50b1614da594c853063a2bbc4ad43f987f2257255ac73115692ab61048a028c8731bc32149d5855209f2417caad171511ae23589d508dd17360ba85cd04d902be29585090a0502ae05780aa89c7138c03c40d5905e2582040c0d503e6020211fc959166208fa582c31709ae12ba072c0e512b526b636a8b8f169d090e1218b04809b01345a746e5965631e4640459592aa100c51940bf92aa027402d8497017e16522f3c5e712b912ee14d873104f1013e0d5804e88cf104c26b83090975095637482550dc911964638a4c86db0ba4233846506d91046095841088b7116c5ab8b29135a111a108c20f0422))) (q (ReplayFast.packedGroup 6 0x172c466881510f61bd2041c8610942020c60140cf92ba21e448888610efe2cea041c8610b6a1fe2003c8c70c7201044ab89610d022584020895912ae001c21289551302312439686ad0add001e4b08041118e255c4aa80c3000e05e42c5868f03ba07d425d400798ca01045b189590cae2ec4572896d175212fc4aa80c3010634c44b088c70c7233c44ab82c513b61b7c3bd8d43084a332400388c70c72246c43084a1046226c441e85a2800f32d42cc8933126e09c46248233106620f443d89b1115a09a449f89130b221f442ad84c9051a001c09280ce84673324162877b0dbe276c57288c712ae1b5456d8cc918ca2d8c00587d915ca2ea44aa80c3136a33c44368a0910d608cc56787c7122a16443b58bd114622dbc31e882516a12b6e4ad86df13b631945b1800b0fb22b244b08cf115b62874577831d0bb52b6e5e88a7d181a1fcc4968b8d18f22c1a340c95d10f2246c430877f0d022e5456d895b0b161a3c18e88f514872bbc339498183ea2582234c207041211a44138aac84e32584104820704e211a44ad44bb918e18e417e899d0ce6068c25d479d89ae1094104820704f61e740d1867291d70824103827104f516665b1800b0fb2350c4b08bdd113a2d74518850f95f207d417e8a1c8107258446386390082255c20d859912c2106c4ac804112ae143c041895511d61c8c3968a230412081c1388b1d12b523ae4b0841b0add020e6a18cc912c2106c2ac804116c6256432b8bb10016231c31c89570daa31946788ac90da22d443248313159e2f6c4bf8447097e1dac3ec8bd114fa255457289b50c7a2dbc59a8141196a290c372871512661c9c49b8c05085e14cc041892d1502114c3fb8301081a0aec0258b61141e0e74668459992ba21e448d8980882f246c430877f11d50e765a48c7912e905064b0850f0836231c430895b09ae105c2cd84ad063a0c6c18a88d5188a117c17b82c5073a0e5c0a08005092e1662521c961083615ba4c0c8610efe1a0456d858b0d1e1b4452145518082255c55a80c3054608042a88c4d0346260256dc8610f421dcc5ca4ad38c962552518ca7d146116664648adb0b3209a22b7c56f12c1268643b8bbb134108ae378828d143d08a61158229136d1e16287845f0f09191e3238278950b0c4c5df8a85097e2e3c5d58cb518ca2e3463c8b068adf2bc40fa81ab035222ea20bc961035606a422f84170add28765d48b6312ae2d4436a8b8f0ed527b654087bf94d60d121f0ccd107c10106020899f12a90f861f08a1c8ca325745f385cf04e517165ba85c50ca11c5e3df87b310b117364b089230b990f163a4854d19a22a0422989ed141e1cf41e28b388b872c1c0b289750af21c5c535874f0efa170c1a24a83971a31e45834a4391ea19ca51fc2eb161928765c98a1c8e2f234c5358b490e2e0d12518cc0d0dca26822cac43f0b2923ee18088fb08190a2e1458197137528762108345961e12c41a2404d804a05fc4b3804c8b4b259c3b6434580960d142d249ed96c2201c1a889ed07b5282e02581c493ef2d844038351081a27b60e289d18096189c37d8968886f334421b8a8108a6283c21f8b6109c526f657c8c57105d268649687f286db0e641b6499b956e0db24bfc1d3156d25b60d78ab6905f1a8c41747538ea61be2417c82f17a624124b3c0250e9e275a495c92d0a9a195449544518b8e1534668845092832ecc4ac85b707b10e9e1d38cb48e93190c3a447ed8caa1fb249ecb4918f225d2370cb0f100e0c041ed82bb0096189c6aa89730dc225a2137c4af135e232c13744e380960af4271492b996a2d2247ec97b186e0b123f9ca8108a61fdc18087f30819165602582bd0b2923ee15d88dd92d2189a322cd590c89234e66487e8918b1a8c1f647f3961e012c15d44398a021fca1cfc3e5087231bc1cf469d88121a720d2c77d02fe069212ac021001e09520e9c79703a617920d7cba9179a06ba313cd5f0c4d19166af8644868b35741a242bd9aba0af2025cd5d0c4d01260258048910b34e46a3488198de2d9a180cd6506010d466b283508c473594311442f979e10ba3f4c7e9085d15e62bc842e8fd72f3c3f548778fd21faa3f6c7e90fd91dbe3b78a8290bf1dbc65f45c78b8e32fa368c8d112b500be017895a846b08d44ae440f8e6e1b420e1c9411621058e207895515ca26d40b1414b8296070a42ec8fb123e23e2428c1030a81170e2e18a80901317a452145b98b7225723c0c4250fdd083e44e84ff041e09f22dec74310ca16f2035c95512b2026c08b806b08e916f64ae85bd070e2cbc13645e1803617822e6c9610d6630922d8c961121a1acc2e641cf92c21e0448487430c721ae404c81e90b62073a3c0c78112c11ffe4b089230d661bf23f9c639135e232c4ee879a8fdf0c244de47a58612274a255c84109551ad64b089390d69139e4b089090f32139a3cfc72d11a51e760cb84688f1b17a42bf475790ba1d4237ec9610eae1bf22e1ca1d125914b626b84130a01101648088c5080906966468c8f0fe606942e1852d12d916c62d88495813e125423a461d918e1dd430e4781924624ac052875794161bda34cc95d120e1a6239eca0f18321b6a249c95d082a14d4249472d92b2172437988cc8a0f141c29585028e2f1534540470789a212cc25746fb8ab234c236dc78d177115362a684368db3) (q (ReplayFast.packedGroup 6 0x109433a8163040e0bbc48f88e515c218ac54d42078f9e17bc36b8ae112b601044ab865d0e6218e429988c712122ad44aa8ad10472292463082c3000a0ba459888230e1212343b141638e621adc49186690bde1f3a092c04112ae050400589590d6e248c00387310cd217c42f787ce8107297457e400b8016192c4aa400b8282058c005800712b21acc42086d08017256400387ff17ba058c0208b6316a20c4c4ab86d5177e2adc25f8b5d18ca256432b8bb115ca287457c8b3512aa26d4005855714fa050435989230e5a001c48482f91322190c3b7839d11a601044ab8141000e24244c8888d0c66221c32b8ae5143a2be4632864302a215646a18cf118f22cdc664885f08a2334449584530e7a1fdc5b0804b0c460f6c2b58d59110a07d409281790dbe020c355416392b20504359800710821ffc4aa80c302c6065c17e8207041207744ad41638082001c4ac87ff176205044aa80c30cae2b9418c8c6517ba2d8c4b68ba9097e2d7459a800b0aae29f4698895719e2191c321876f11a629ac0b181a315e1058e4ac88c70c721acc491872d1a8606e44ed87f7199233c44ac890913220e7432188c70c721acc491872d0372276c63c8162873b221c4ac86b312461cb43be817f159223dc30f823082c724ac59b8a8110be2c3c668804b0e7a143a0a0c58912c2058c1d489590cae01044ab86d516c62d441898bbf1762170c00387310d5a2d943b58755110617ac5678955136a2b9431e8b6f18ca2adc25f8bd1166a002c3ec8a7d02c633245cd8961084a11f42ac8d4319e227242c586df08d21fac0a08cb5150a0e7421b41638082255c2e189590eaa1ab400381630086220a24ec31d0d49058e4b08d4300822d8c4ac86571762002c4ab85c3173631945a8864913921b541898acf0b162efc4bf84bf12aa2b940b187d9136a2f4431e8b6f08d233246328b3514fa1b7c6988cf113b62b2433c89a088d310944ac87550d5a172437988e30ae21274624816b08d2256a33ccc7912e911f64ad89590efa05fc4938ac911ee11f2323c9570daa255457289b505f118666648a308b8722744b0842512c20a3446181f50c8d165e0948bc08b13258421289308aff2b945d48b6312ae245436a876a8a1f25a4311850e8aa301044ab88d9051a2752287cd590ad60f6a273c961161225521dec9610a2a07d427e43a988361b421a1c95d0efe218448d8b95063a2bbc4ad40cf92ba21845a2877f1236033c4448b208457256402089570c7e2b6411542678082255c5cd889d04cd0c665ee850e85f32ec44ac8b6312ae2d443248ade85c7231c4ae891b10c21dfc5ca4083918e1dfc041427192ae1a3c17c859313e9001e003893904e2192c4aa4231918e1e6447a8585168108be463823d0eea0bb44d58822800f09c4003896104ee2552107c96104020ef44ae86551966109429a8d4300822f7444e8597199208c4107895b045e25c213bcb090aa109c600388c70082255c4ac86f10c7e09c449c86b3051a248c34b86e7055225542e58bb70186287c13e81a303562d042c287990ea2237c27342718082255c00389591a8618cc5b188691762002c4b988c70daa3194678896117362f7444e855704ce2d441898bdb12fe111c25f876b17562be41388041000e25844ab8b9b084a15bc4aa427192ba32cc43c891b10c21dfc32a85a7066621d413b89590c7e1bc4401880117c21b9c15486cd04e109de3ab888d1a623324518427184ee2aa2133c1f505f9077626b827a800f001c0ee89390c962552119c8790ca1077600389610402077420b83bd12b908c66328b63181e155c4ab86d516a20c4c5ed897f088e18645a98b73146107764b088c70c7201044ab81dd000e258410083bc83bb257448d88610efe033c2c48b9512b6196c2c5868f063a290a0dcc58b17e506c64308588824b231c0208957058a25ec2c581dd0976030c4aa40078082255c4ac80070d660494491872c824b01044ac80071272255c0a886b3126a24bc4918125036234c40dc8007024a231c02089570d1e162c49c863912aa030c25d879d12b506e62e6888712b6231c4ac8231196a31940208b630cae2ec40058bdd0aae2b944b68ba9097e2d7453e89550b9a10ac4ab868f0b1618e436a84d70372296c2e58acf119a24543b58af9199208cc18e8501135e19ca119c3431a86319467887c71116355463c85c28373030c02089570d1e162c46386390b9e0b0447a878d0afe0a3433c8673106e1cfc0cb8bb70f8a0c642eb82a705c6130c25b81b9173108c643088d5109223c42e741b18082255c347858b12b2248c3598909126a24bc463863912ee1b44339865f036201044ab88c70d1e18e42c5895912461acc48489770da219cc4ce829b034601044ab868f0b1624e44aa895b0f3a26ea0d8c5cd09ce22542e588cd06860ea43e0412592b2001c46389090082255c0a889230d6624d44978639058a1dec09282c50ef6256400388c7121201044ab815112462b246328b630cae2ec4005893917ba155c35986390daa33c44bb86d116a219241898acf17b625fc22384bf0ed62d7457c8a7d166a06c4162877b1246054446388e91162159c13382850b0a08f4492880c836317346a1888712aa2b944da8bcb0c862eec4698083196a1d242a68a8108a627dc36d8c79166d049611888a50ace22cc14285850362) (ReplayFast.packedGroup 6 0x68c50182f71212117c066808705fe141c11886b302a2248c1b5872d12aa08bc62087430aba221c137423180aa000c0c7895b0612135c3318c5506d62562117c123024203fc50a8bf1080d08ae4b8882302c22faa108cb0712ea083a0c7c95b0362015410889550082255c061800b0006054431c84d707ea17344438163031e231c2ae833d051a1772108c9590c962552107ccc9177624ac46989ec8413024c3038c3a83a3230434886728363000c4ad830913a5066e6598b8d12ba1fb45a487bf0caa1e3a0b1c42b071d020e443823080ab01044ab895d0006256c4aa800b0f4a119c146864914722ac45fd842b071d002e0018055001625544ad8961085a030c1fa84250612135c0418a05071e16b461a88cb0ae6130425a87310c7209940438c5f0a6214ac0a0ca1501f104b64b082050862080448780171175049602b831081a72d444d64099879e305202ac95d0016256c53d8003061218e4398804112ae197448d896100aa080421285350f02231c2d684ff01320e1c0cd8c5f04ca128406985bb16e20842069ca7b0c721cc402089570cba257448d8ad7118e30140cd8c5f0249015600580d30e62257448d89590c72015402089570cba25840018a7b1736256c18488c70b5a30140cd8c5f04ca0496377897a81a7000c4b0878112b5033e0d8895c80df047c022835d00dd02662de895c812b189c6a189688017002c4ad8003061225741fa89610082255c44e84250fde10b426b88130b5a31543248c350cc6130419b833d096a2ab422f808708c215cc1d980ed051204b45f8408385ee2ab4019400b92c2020c100800b0efe246c43080030082255c31c89f9084a1624488894d116e0a144bd889d097616444ad838f06760a3404a408392b2195c5d8800b0efe246c698896117ba000c0208b6312ae1b5431c88c7114e10944ad84d70f02063c5a881df06262f6c4bf8447097e2e043b58b5d15f21314020800312c21e045ee89550c8e220400186611a8633c432a841713b633243f587f3125a2e342b78cb28017256c2798002800f21bc30b40038016033c1198099019e1adc005895d121a2184003804112ae034c4ad841312aa2b44092831d02822a4c49484d7010612bc00184bd156a2e2a0a0c95d121a297c430804112ae2c2432e8ab50e622e2c3d5853315ea18b42da85ce824b2b4420988610bb6102463084d71386020a069c0990082033c005800712b2255c3aa86b7110617bc2f8895d0ad9033e4b08099001625740208957019e0c743d0895b10f2246c3338aef1126244439888191151033e4b080cf001625743bf891b10c2231c0e840cf92c20264005895d0082255c4ac86ad019e1cd443c891b0efe034c18e87a10b9e199c4ad8a770c6210ac26b886315de232409288a481a7002c4ae80cf01322184020895712362564398815f0c72231c02a858b13622e6c16240cf808225644ab80990d5a002c003895b09ae258420d88d102810266003800b12ba033c2d8895912b6218426b80990522065c1048413097a2bac38c831b062a034c4a481628413002c119896081330104003800b019e256c4ab820912c208cc209895d0b622564486886110f21dfc463833301321e6411786b8841325744b088611716162c43c88c71786173c32d81de82c72554151827c819f033c0b1827712a9058e067800b12ba256c0b182330a6a080426b842510c2124c0018ad10105033e212800b02c6256c4ac86b3124608240cb8bbd0456126c0674209800e002c0b189590d66256c26b84250082255c119814083bf162c347890b0371058e10481df03ee083c29a87df02c5083e0ef8007001625740208b6316a20c4c4ab86d5177e2adc4308959176212fc35886af0b9e216410785cf12ba218448d89110cca0b8c3fd8633111a1d5a107c00b12ba2b942e786570caa32cc6328cf1008234c4171897319921662104c00b12b610940cb849b0686139c1334207971e20ba0efcbdd03be15140b141df800e002c4ae895b09ae10940208b6312ae102c6a1814116a20c4c36a8bbf156e12fc5ae89590cae2ec4632899b0aae257432a8861196633c4698891b0efe18e446388a7114a111c3b58af9024a2e544b9861883a32e5413b895482c7002c4ae82011236297c678804112ae34c43bf8639118e24444528819113a25ec25d858b13b622f4107414192b22574205886112361dfc38288c7066605044ae877f10c2246c2d38819118e18e443c831d0f4226bc3a881b9111a18cc44c4141972a216434b8633116a21f43a9412592ba1dfc430891b0b4e205c40c88c70c7221d420b887912b20c742e789af03be22a40dc873f0d9e22642b88759153d002e003814102c6002c02186d712b60a44092804112aa29ec4ab896512b214ec35b86fd123e25944ac890913861cd44ad85190cba1cc4463809115c2074441085910b0a30ec3c8813d07ee120c165882312e2059c51f41638082255c00381410016049417787310cba1adc35a8a8d0dfa18e4444891f13c61e5457086d6824b049402081410016255435b800712ae010c58489590eaa220a092c14112aa04940b18535040a0a8c1008a7b0bc6060c50182830512256c0ff841512aa307c568853b08f60b0c0278a330f0a0ffc23b8a3682c7049429a820102820bbc00587310082255c32e86b7000e18e4463814b1392))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc463837682bb243c1738b16828f0c5c4ad41198eba256a089c2f9083e256a073c1a30cba0572004c41b05f207d406e800912b60c5c5b483dd0a260a7c4af84230e0e2fc2004c2f903ea106c004895b16d6257422040d792b218fc38086ea80130be400581f508362ba406b89590d82248c06e8bd712ae2b1c288828d073a197400480e716d6256a073c0d712b20be400581f508362ba44918bd712ae1b04530839d0cba0374563895f08461444146895d0e3a256c18b893916d20f74073817702f2162c48881130b161a3c4ac86c10cba106c3b987e513521c4c5288789060a093c3838bf08227044c10a863b166214cc20087710e5e1bfc1d040e792ba218453089590702169c3bc86d9041a0b12004cb890d4e2704178895d012602140a3871d0e3e0c7c40e881b102e20644bd89e30e5e256c2018b6901ce002425081e30232264a004c65d0b1606e420086770ee21324004439d801607d4146897912c625743bf8112870320644ac86d9041a128206bc0d705f30dfc1c08a0305f10e1e4ae876701ca20744a6875f0a2e30221c2cb9d16a20c4c36a8bbf070a111c3514385973a0e645a883130daa2efc5d2844707d90dde08984551885076635181d886bb19bc5b7435792b214d4566434392b6040c08e8b82863312041fe841085ff16443038be285f32acc4ad42f785d60d4a177c4d7180d0b8e4b08907150d02b64b086c1124624e437e4097812e2c6203dca8f03b901de03d8077042500e604b80ac806f00dc01c879085ab18142d04207820e255c5b186d5040d0af643587bc85230c345d28abd18262efa135c3eb07c609ac4ae428992ba0b541fc40ad815a084a142c12307de03e213bc939133d09be0f88a5883b32e745e881d907d909ae3bf8ad484cf2e745e6830d17522e945b1895716a21b545c788c484cb116c479800b173908e61ec83c10cae2e7418640f382762d8a062c0c507c603ca119c95b0dca0c24632417d82f605f42dc411b961e046a0c7cd3112e6063a118cb0f100e0c0420682bb0096189c6a98d5512e625a4247867c84032d345dd8b3f0edd077e3f589c710ed034e5b180d312ad046e15e89690c8a046a0a5c6e50295073e039845e829725d44968b4915023344507814a83632e1c5408453019e1bec21b414b88a62d8421f814a831f1fdc587814b8602052a0adc35102b50616311856b0819056e505840c8297012c08dc2bb0819033e4968a81161e033c4038cd106022d241ed874f0efa0aec5a1804a819f1b845878d530c6e138a05ecb4d010f1d2459f8b488107034408d404180fe115a005c04112ae021c067800b12b60c5c26b8663017a01044ab80cf0016256c18b84d70cc6021c06886b312462554041852d0b36104c0d58633156a01ac23f895d121a052c13b8551155a13c426f414b8e162232041c0871246002c4ad86b31212052c4ad800b0082255c0678955062e135c3318197035601ac4ae8861156222dc2da808282972acc5d684a4817b258440985ad0eba315446481a3017a0e1c31987450e7e25541bb895d10c2246c3bf88b9116a22dc37c86cd0eb21a5a067c00b12b60c5c26b86630082255c4aa80cf12aa002c4ad831709ae198c0a5815b18aa0ddc1ab823282b7002c4ad8955062e135c33180870082255c48485cd08562fbc2528501135e06ac035895d03be2e5a067c961102616b43ae842518aa128c1bb88c9034602f44ae886103be033c27d89e9098e1e7a0a5c95b00160c5c26b86630082255c296859b0826068c0d58b1f03be01ac5c5886112b902f64b08201017903b65b080ec8203040c07c40878202002c043875d12b5021e0808087001601044ab865d0e62052c4ae891b12b60c5c40988c9070e077c067414b8202002c4ad831706ee2552080c00b0202256c4b08317030a021c0cb890d0d6e24e42d44101830a256c26b800b062e2584043804112ae19740ad814b08262c7c55a88610201052e4ad808702b625840c288611562052c4a88a0c82b7056c4aa418592b6021c4ae895502b7002c18b84d70cc6258435b806b0a3206ac252410183be2e2a076c595100e1bec47d408792b2192c4aa406b88c6294a02ac4b5099e12ba005c06b0006065c00580550d6e24e44ad84d7061212aa037c28d0af501ae005804112ae015432e8939000603b4212895b0612135c2d688eb119609ac4848c0500d6021c443898880d7000c020895712aa1a4c03784d706121094061895900d614d411c86a081db002c020895700aa255406187310cba1adc49c800301da149c54988411252256c18484d7095e1ad431c8889119213040ad80870f2a301462f89590d262b44151853b00de040411589dd030a120c4f989868203256448687310d6e24e431c889f070a16d40f4849481db002c020895700aa255406187310cba1adc49c800312ba0fd4076831d12b6135c04886b5010e256456882a30a76040442084af119213040ad8c05030a1a4c0e7806f031e3102076c00312ba0fd4005804112ae01544aa87310cba1adc49c895b0612135c04886b50c72021c4ac8ad1020214ec4208a8d095e222446484c102b61e546028c5f10a61a4c305806f01da063e241822a810f1cc435b89390ed219a202ac00b0362000c02a818f0c72256c18483f50082255c23384d7102616b4216842518aa198c46484c1096a) (q (ReplayFast.packedGroup 6 0x256c63c8317049a1c8407a424d97ba002c0048aa30ec22e740d581a916c62f6c112830d097e2e9c5ae84c5049a01ac4aa424d99922584491803b1a62291c5a8895d196609cc59e89070caa05942f482351a8630344aa85bf158a02f459381ac83db257440c861a83d72554325872101e903f62aa896081eb093c0f680090196258407e80f5109a09cc0f5895483db2564491800912c107ae044895b062e0a342ce890f033b004403540fd8826093c49480fd0a0a256a07ec00b18ce10cc115895a81eb17bc56940d58bd62b4a065c24f00122584491895907ce0c3c494884f148e255432585ef0be217ac13582770502257404480cb05a20b5c2ef879901aa20b407a825503da0672065c28112ba09dc52383e712aa093c00489611246256432585eb0be217bc1568271061e24a442780cb12aa093c004896112461782065c79901aa1bb4416891707560dd406584b5098203d41df80fd0a51032e4ac8a4707ce192c2f5826b055a0c3c0658299052a256402a84a70a5206ac0f68c168197256404483e704d627c41a083f3019607b4241816703d6036c236419d849a0afa07eca15052a0d0207ac26b12b20b0c60b816103da06ac27b80f5020603f40ce428192aa093c00489611246256432585f10bde213c44f427792aa093c00489611246256432585f10bde213c048895d113d09c6127800912c2248c427842b0dda241c4aa895d12b2022454781ab0066256a135c11f1451093e42780090df908964ab86d516c62d441128bdd0bd625545728acf136a0f92112cb5115ca081a026c975009906b6664865507c1064e483866c828f08940cb8aa303e207cc18f800912c22abc4ac892301a22c5450b82a9147a129c4648a390dfa20e442581470d0a0b1c4d3824f12ba17dc34c8b450efe241c3f0819303c606b43cc424f807a0a341f18b7f14f1092645088910c5108961128954847f07dc3608acc844b08945608958844b00246144223904e07b20eac5170a2a21d40ea891080bf298402f8a2280cb01944ae403b80761b544ab403b8076255210fc7f512c100ee01d8bd7041b09dc4b0420b92ba241c552403b80761b544ab405b80b625820e0cabf0212245a0dec1f5037a25820dfc799038106f60fb81e90dfa016e491895880771b5402d803a80bf248c212896080b70a340d0895512b62f5c15280c300b625842e984f5050500ee14681a1187a00ec204895512b60a9406184dd127615d402d805f0d3a0c5418d8947050500ee5bb820b12c2068436a8c3d187e2554152803b1252248c5488959037a06fc0f480e9047d00ee105828d03422554152803b05021bf201dc6d512aa030c15281a100761b5a105cbd712a906de49181b684130a3429c41b7814a1bda0c8c1a30cba09e2026cb9d0099020e00b8011002a08244ae8865010605f40bb8001036e2574432808302ee004400a8431001606444ae886502fa1cdc30485f50416068c57889548417206447e84d7119506460c881a30cba2bc44aa41918322024c06e86070d16263c0fa820b0c76231c2a5420b8a2e0a3410a41b792c2241c552897b036e082c0d184270321082e00b8011002a01ea104c957034201ea0dbc0dd0b6623d20c8c17d12ba17d440c88fd09ae232a041c95d10ca05dc0ba81790b0e06dc4b0820912ae30b44bd828d12aa030c5ad8083034603744d485f50e8e1d04302820b032225742fa881f12c2030c289829f054e07d446389fd10260fc43bf87c084171a0c2d082b9055e0e82104c011002a10c400b8292836f05dc49c892f126a06dc00b8001002a08244ae8a970b0e05e40ba886512f6054447a82c101ba26a42c985f50e8218144aa83a10b42267c15782708413255c2138292836f2564325895482ef004400a8017032e01ec4ad4147802e00540cb801100f6256a08cc00d002a2e8a018c3b1006201a44fd41138dca2e344b38b6e81cf024c3038b56814f21843e040a1920e18bc2b48be70da6109423f8b1280c302c411180610142029c158404d9692013405e40098012255206ec6070c1226a205fc2490db22562041c2a90e36144a004c2f903ea0a3406e8bd712ae044c07388c7017e1dfc041817712b6100c430820d0226002405f877f05f2256c463814701ba100c430833302ee020c5eb895701ce07d43d082090a2e20d40db8425099a046427c895912522b1c10584a10b1606e43e0862f0fba0b04165815c841b29b43e58c4311aa16444ad8957084a133426b844112b22b1c2d384a115ee0b644c9805d13b1082e31a8b6c84130be405f808303ea13f20bbcb6b12b502fe4ae8b6b12b5020e14680dd0efe241c05f81770b22020c2c584a105e505de05f81130012241c3bf8147118e256c2018b6b10c219444a687c1059617e40aec95b0b5a135c62a81a905ee0afa05fc009120e1dfc4638bd712ae039c46d863511ca23b4452817703ea0be40048907118e02bc3bf8635114a089410588bf11b623b447282d9017e109414680dd0b22020c2c685850f5e1e6450689cf059606b410480f70dce0fa424b8c1d02b905de5a0821f158227ac38688d6817f00244838113084a1dfc46382f903ea0a3406e8a6d02ee0c841ee83e307d202fc439826b0d361aa45e189cf129a0b6431a88e511da1e6421e82ff16ae1f9c16581ad041608940908497015e1b9c26a815c82ef) (ReplayFast.packedGroup 6 0x24bc4b040af8d922582050c95b09ae14ec17481a7159502161468085019203ba04eccc90caa2d1a03ec01b0d410166204840310a9006e00d801f0c2d000e4aa8bd7000500c605d83af024e036c1a5400392ae01f44ac800315b22b1a001c00312ba002c553863b03ea1454048828d015229cc004842512ae01f44ac8151124602740c880310d821cac49c80d714c2255402c807d12b2248c00589550122145453986c114c224e43958aa7084a05444438795014203344ad405991f22174480895b118e035406c8ae100b21c4c02189e280b30284066403192ae002c0fa828d00fa000c4ae80910a2a29cc553863b013a06444ac892305ea09e428980af035606a4476845f01ae298428185310062016446381b9058a256c3bd84d706661e6416585cb14061b7413188cd05d610244d28252815f000c4ae800b154e18ec0fa851501220a340548a73084a255c03e895912460bd413c8513035606a4058845f0a0602bc298803100b2231c0dc895501e2231c0058aa70c7607d428a8091051a02a4539895912461e0c22688a71156238446b8a61058a00142b3849700c103c60e683b518020fdc1f784d501e2231c03e895902a2256c3bd87ad06660afc16585cf0a9d03c636c825b04be09840ab8173079a054c0b7894b12fa11bc43182ed01b61fc41e485c11682035c2c280a48133256c51d8aff013103664368c6b144a215206ac63b051a024461d84d30af6125c0d980051861033631d88c709ae2cc40cb81b50959028600581f50a2a024414680a9001201f44ac8151000a256c24b88c70f7a0d043c8885310aa19342c885cf08121dec3e082cb0fa6057204ec0c312a901862c8858d0f2101664ae845f0a2a024405483f503d626fc02c83ad057e0424399861100c100c64ae8091015221b41d6886b006102065a88107173a2d8c5c786a312ae2dbc0f080d30d2a2b3a03ec00312ba2cb41be8183121e2552020c409061207bc1ab8006805f231c2a4400392b600bc18e842511de255403e80030f02028426b802f063a07d42128c550cc6204c02a84c1013a00bc18e84d700fa010417585fa808300bc18e84d70cc610944d78c550082000c3c08957118e30d406c82cb010225640a885ce813b0a3400580c31586027426b802f063a0bac565409d986a02141a0812102462fc404e80cd01861424276822f18710336054850316fa29c424b845f02a60ba40ac8133079a0f2c212838f07e214c41538406813b0cc411b408183ea0a8c1b58c3304162fd203ec04112ae000c3c080a1084a231c26b802f063a07d403e800306b6255c26b802f063a204c193832b06521eb433180d9084a30d40fa8357051a002c06680850e5602a407c827d054e143203ec4570bc2054462a89af0cc6204c193832b06521eb461a80d90596020450c84ed08be10e4105897b11fa0bec0e5863b04350106001890709ae00bc18e82d3103a255440980f1005e0c7440984c1084a015426b881d05a614d429d807d13c20bb402080d480fb030c15182d3063a07d41ab845700fa02741a78c3481e3256449189e10b9203544078457106205d40bd828d001620a4136817d01262fe206ac31d05da2b2a001cc65001210940178ab916c6000c5ce836d07320c745778b5106262f6c5d287d909ae02845f387a30f420b041658c3505d6060c33189af18aa31e44ab828d14721dfc43086551a62231c67881f50076332406a85b713060dac0ea8cb3070a29f45838c0d088e29ac35180f117fa08745938387171a24b41148a81176612c41ae89751692334450784a9009606146ac8d4312d1035614681f512b2255449180a50b96030c4668ac70a5e05ac413846b09d6086410a8a6104ae0352078c63b115606e445e882281ab1f9c45540a1805e0c7400481f50a22119c4098003089628e4146821480fb08ec48c402f801221843bf802f139617c42ed85ef18b6256c0c988050f320284581402f805e1dfc51c890710c22554061800b051a144c53688c7127e2d5c082810312b6135c4ec82d910522e52017c95b051a07d44aa80c30612135c017800901e2272c078824d12ae1e040a889550186231c483828d03ea064418484d707f6002c00489bb0a2601f41538865152e215c204846701aa29142c0805d0b262d041a6898f04962e2206ac309051a1e64160879b00021ddc3b28a0305da2b2c04287d4805f25641ab85e10c9624e401780d5013100be4aa8247005d026618484d710de1a8404c861681e309344ab878102a2248c463828d03ea25540618191032601f44328b750bfe17f43008b4117fe2a5203ec0c30a260a9c14681f51376135c1fd800b084a2b0c0788a03010a0d0408f848301fe01f427684ef015228b2078c2a706120fec061828d03ea10940c18a1b015e0e3c02a8331066a2854078419392721c842f785f1032500be01789a2849b25545eb40cd851a12bc3318c350656033440841eb830629ba0adc53502b506ee26083f2826b1cdc52640f581ea1c840f58959001203d412681bb109a213c41d824f03d6256400480f503ee2a8c0d481ab148e0a3413e824d0846002c0dd884d109e20ec1f1809108c6149408a86a7086a11341fc83b7167a04d42f4866512aa134c187805512a5093e4ae8b3d0cca119c4ad424d83d6256407a81bb03ee2134427883b108e291c0a38b510626))) (q (ReplayFast.packedGroup 6 0x3540ec800b173a2d44189830d078231945728107174a1f6436a830b014e29f456780d518f2256c4aa89b512ba32cc32a813b05fe04445b1826b12ea002432a800b19e20a3466480ce82a32574207817d185a19fa06ac00900162e745a88313061a0f046328ae5020e2e943ec85ef0dae31e443e89550596197436a89590eaa172c35f88970aa6121c3348bd7159e1ce45b1826704d629f41a1842503ea2564463815101960934624837b038e280c06a849d00a50d0e4ae8655199232cc18f82af02950cd65b0880713a20712021c9550bd628ec194895d012214544ac842503ea0a34065824d03161c9439087130086288c31d8a6111520014463849714d2152a198cc0d0af21aec3728aa115f10ca60048c7900162e741948b5106260c341e08c6512b604ec5ed8ba50fb21f8c5b186d51a8633c41988a810a9a2e345838447014d0cc6004865519e2332404e8c0d08f203b2195c00919e2027407643298012350c63c895b18ca002c5ce8cf10076065c24e895515ca2f5c5e682fb16c60c341e08ba50fb21f8c1938b07171a15341578a8108a60024678809d01d90c9e0058b9d15ca2f34186895b05f62e940538a6d16150c865998aee863f31e40b24319840e2be457188f3121e2ec2180cbdb17520c4c571828b16a10bfe5b18b5104ce07840b24299973a20bc4ba80fb0b4a0a6217dc13b175102562548637012a071217cc4d9009503060608a7484ff002c5ce8bdd04fe2f5c103425b976218946328b9d166e259c12d42f7961e0adc540426380162e74131407f88e601fc2cb835285eb0e9c65942f398ca31e44ba42f1976225645b18957097e2af434f8bbe85cf0c641ee8480809b2e74417804c85af259c2cf414b9a8631946788cb302ca24b4540814b0e0a1b1a16ac51509c10b46204801b12a90aee2c8858d17c50ae60bc81b911520a6c4ef421d81162dea109c2131366087215bc6550c190ad63728110852b332414a42b197761fb2157c655022109c61388958855b047c4aa426d812618242bd41b190da21942bd40cf925a06c45408b4908f200943a780cf04da34c2151c1c512e6012a0a5c97516923344507847916c2052c40386fb11ba071214ccbbb12550a563f5842f0caa31b2149c14719e10a2665a8cc90af10a0e4ac8bb300762d3c2db8b6e850323cc137426396a2116c223826284030a34100427786ea0a2203ec95b149201f2139c92703fa240a0d3c95b0bbe069c24442718eaa0c1202dc97901220a5c0fb88ff00b61bf2038c95d0122093c4a188670a2e01c2137cb6f00762d3a136c1ef131501b64ad849700da2f620a2cb5106262f6c4ab86d516c6111c351814484d7255457289b503c1098e47989bc813317ac4f7809881ab030c06a40c98192005461c411980260462126c28d001620a20e2c1c5049a0d42130c317063a214a12fc9290a6a1ba212dc64112b5070608283428007000c3f941bf849e06fc4b0401b803a006a0bec17502f906ce0d981c112c1077e0ef895a8473000c63142358a6a29fa113c28d14f10806005826e83db000c1de41d9884a000c49841cb801629c20c5c00b14e503860f980e0830f002c52541518006230a043c08712b503ee100895a817b02f44ad40d18016319a065c00b154d02e611c8940816f002c5ce87970619029e5ce81d881072e945d3836680df255405a89e512b60dd4065837f049e25745448001014a1c2c613806f0b5e1dfc2e586f712aa02d405b80b910c207b40e685e70b6a255c26b8501135e22a4201824f0002306c02e80830eaa029c4c98b1a81070adc32588cd044e1d2c3a682b5072a2114405406f81960dfc127837512ba2a2400080a50e16309c2e586f712aa02d405b83e712b6100c0b184d7109e020c1a982b3065601ba065c7a30195029e4ab8755014d032e1ba895d0316061c07d80b9016e054406880cb06fe30a2065c28d04fa21fc0fb80ca83172184332418792aa02dc4ad840304b503ee1ba895d01f61e8c430866482a32ebc4d740a78efe255c4c9897b118e0b1434180a7099630841a940fb81f6061c0c583e70552255c1ba895d06fe255405a80b7017200040a383d312b6306c4c9838f09ae040c1a9832b06be30444b08151120e219454b898f05821a3c0e58587030e0b5207dc3e706fe255412780b704be02dc42282a912ae0dd44ae837f1512093c05a865f109e0f4c41c81ed046a25ec343863f058a15f42c980fa84bf259437e81f7123a0f4c12d880901ea03ec2c88c110206306a12dc05d1835095e31a88bf13f1081e5a88206838b0714206425594062a8a0e2c1c500060aea040c08112c108fe11f8960805f00bc4b0411b8006046a0dbc1b712c1093e4918960831f000c0c741b1800606c2067c003019d08c600182308297000c0a540ed800603b2096c003025909360018300848f1a644b0423d9272258211dc0030a8908de28f896080cf000c033422f94722582114c8ab12c1086e27a89608417000c27e4149829225820f5c00313f907365068960836b2d144b041b3964625820c9c68912c1061600188ba830705444b04173952e25820acc54312c104ce11e8960814b02944b04123800613fa090c91f12c10426443896081ff24844b040f191ce2582077c6c312c1036e362896081b31b2c4b040d792022582066c88912c102ee49a89608163) (q (ReplayFast.packedGroup 6 0x274c00180430356004400781f51555010e004804312ba1954659800b173a2d44189830d00062f746788d4300a62ec44aa8ae517ae09fc083826701a62e9c2628cc9181a256c63c886f00aa059402882b713ae2a04229876d017a0274076405592aa000c0618513054e0a7c0fa842503d60fec4ad830906b215041ff805512d5014e001864b12a9010e001828d019600ae0fa889d03da073c13c400383ea00ac4ae851504160df4015895d0006256c21684d70612109461a404182ea010a01ec32d159500ae0fa895b00060c24020800b00560fec4aa886f05a2094401e842d084a024420485150416048c1c985310496150402b8067102616b41f880730165010e463865d02f206e4454863b17ed010601e8091005625542048003001614544ad8309084a10b440985ad065a150402b8b5500ce01cc10b402b801221842ed80030f661ec401e895b0082002c28a8003085a0c8404883f50a6e197431d89a9144e00ac5aa4041801221842ed87a100061ecc3d187b1007a256c345809107ea010421683210a961a3c14d84a10086076401e404392b217440158b55008625643aa842500162e242d1825305da0c142b885cb02d6097c4db4043855a1cea015c309007e2f7c01585ac808300f44ad863b0016024428a80030612109426b81f503d602cc09184af041614c44aa839307e100f64ad80030f020024382800312b60c243bf88610cba231c01e89ef126624dc02088570f66204c19e833b00a61094001800b0d221a3428d855b00ca17d416f85170126010c0fa854b024618ec0598be480a71c544d44043853609b44aa404192b61c1401e893315c21024463865d00060c2421284d7102616b419e833b15ba0bac61a87150ce2021201ec0090016256c463865d0e0a218400189550086010400488c7000621842f7805312aa231c001883f007a0b64615829b013100f638288c700862b8432e8713007a19d2029c8590e2e173c31787130a95010602c885310aa27343d987a115c226a4339829b0e6e18ec31782c10082256c26b84250596000c18486bd0b9612bc0ae82b317f101064ac804103de0912020c00300822562021c739074500f631d887d118e218400581f50baa24442fa851701260a3410a400392aa010c3938715051a29ec0fa8009126e24cc005800316121b8c0d588c7025a2aa44ae87050079000e02187270e2a0a3453d81f5001224dc499800b0006231c55480530006010c38a8727118e2aa44ac8723051a29ec0fa800b0a2a02440658b890c7604d42a5859118761e44075800500be2cc2029c95d0e0a00f643085d5122217d428b8093042a18ec4f181350a961a443468ae10ab616440e480f70f4e01e2001ca7b032e27fc15381f5050e0a34005842503d6000c048829d03f208e4301803d0509000e004800b173a2f5c5b1836d18ca0e640cb849d0bca2e943ec81f503d610946a18a7b13fe0a9c143828d007633c44ae8cb30caa2184193895b18f2332453e8b071602175c4638c0d1a62130c25b8bc511aa0da450a80e7171a17d415b881d13b6000a021c00b0086014c4ae81f912aa256c0cc845f03d9014e029804312aa256c0cc800b03f2117c0f6405392aa010c06a895500862c24029895b09ae10946598955136a010c0cc8ae50efe218400582971762029c194806d0efa05fc698814f097a03cc2f785f1001607dc0fd8b550cd600043ca8271049202fc06740f3843a0e1a036c00912b60bec0058b9d176223cc2f58acf179a0c341e08c65174a1f6463c8cf10652259c5e88a7d00da0abc2a68a6b15021d3c3be8b430962350c0048cf1013a046a06acb0912b1033e4e78212814f00240058b9d0bd62b3c4aa89b515ca256c05381c305f623cc51d8cb318f221846328713032e033c3bf886100160a5c0fa8197070e1274463808b023a2d5a067cb49093a231c4ba88d510b21f2c1d18b6f10fa21ec19f8a4e814f03cc48a406d960e2e740898a111621014e00488611652010e632800900162e745a886d506260c341e080d5019e25643aa8ae5020e2e943ec80430dae07d443e887b12b631e4029865510c204ec4e68a6510a62d8c13387a10b9e174453e8b07084a0c1416784870cd2225c62a8739159e06140d2826b19920a540a54053801619744638043051a257428a81f50122085431d813512aa0b5400486d712b6135c4ae80910a2a102453d81ed06f60df4501849d1532214c02987bd020601b2021c0cf12aa26d45728bb1118e197436a8b5118ca002c5ce85eb159e256c63c8bd70e262d8c1128aa912ea010c389828d1476231c0538091019607b431d839708aa152a053c65518f23194004800b173a033c4aa8bd7044a25d45b18d4316a20c4c18683c115ca041c5d287d90daa17ac18580a714fa2b3c4da8bb119e232cc18f82b5022215345408453066a0024678809c8087257465a824d0222249c0214111973a1d2416b8b48819f255406782050221054649584b91259033e57289b50b6e257406786d516a2041c004800b173a256c09d8b63171e1a8c430826f044a07845d98853159e1d542e88896819f002c5ce8b5106260c341e08c6515ca041c5d287d912ba256c09d826714fa31e432a8cb312ea0c7c15a8cc91a86257400486551966002c678828d019d044648780110259035606a8d43022221ac0ec81508223) (ReplayFast.packedGroup 6 0x2162020c0990126035c4aa80af12b231e406680d903922d8c6078055173a0e6451785b71766022c5a8831317b623cc5e8843b12ae1b544da8ae5010213140fb8d3100ca32d40b28289008225544ad80650e422922020c0bd12aa256c26b82ed0eea000446383170a0a022456586150852059c3c3846f046a04a428b85df008217640ed8158817b33c45358cc918f2015404581c912ae1b544aa89b5015e25642db8ae501022d8c5ce8399145e2ecc5a8831317b623cc5e88165013201640328a2b159e167c05e854d19a2026402c85cf01ae153c06680d91a8607244ab808b0cba01946788a8101d6337466f882b153a1c3c45440fd92ba01e408d88011221012e6988b93161e02544038a0f038a33c40258505168503ae507833481b72a3c257408b828e016404c80650b9e022c03c886110b203f405f80d9100a046a045c055052e024c045815d024207245b180af181e2e741cc8a2f12b216dc5d98ae5035e23cc5e8843b18ca29f404c805912aa26d40a382931a62019465a8d4306f22b3c585895b18f22c440048b07022625d41448a6b013734c46648043150202545878273100e0a8a045c14700b202640328a2b03922d8c0578c0f00aa2e741cc8a2f12b216dc5d98ae5035e23cc5e8843b12aa0a4c0498d3116161884004895d1966131418f82af14d6036c4ad84d710de18844ae8079015e25640a18047052e051c02c81f700ca125c04d8409130a03ac0328aff011606c422c40eb88ae21840b6885510b229043ca822d15ed026e437849712b60c244ac801b000e177c533809b16f211d40858c1a81b7350c0578959003a00840e38b590fee0bdc0ad40d195ca09ac4ba81108127256c209809301a2002c03284d714ca0a340de84af089611140ae821481a3024c2f785f100ca1c8408440c5810e15dc3c5843f089e0be40e240bb84b6217a050c0fb056d024e049806512b204b2049c1d512aa024c24b847b12b5024e4ae800b012607dc05081cd0392255c4aa80930e221974146863b12ba0244232895d018a29ec39087bd01b502861468114812707a40ec844b0c7601940bc80bb0196024c0e4895700162574292809105360864120860f0826073432e895500ca07fc0e78713014216440e88ae705be0a3c26a8c4e81431c4c061829b04321cdc0328bdf01ee0f4405080ea81270764225806502f2032c20981cd0392255c4aa895d0a4a024453d828d03fe03440c381cf03960904049844300ca14f420980910392255c2f885ef01ae047444d87290b222884115895a8127078431d81c912ae19740328093113619d457086d683c3047444787290b220a1426a84af07a211520ecc00b12ba019414681bd02290756005895d0a4a0244032824303ee104c0bc892914ba256a0e7c95d011209dc48741cd88261b420e4c14912b2255414681a101860a82019c1ab006501c60bb8ba08007000c03840818006020202dc00300b5071e001823e815b000c05641b3800606ca017c003005d06fe00181be8387000c17141b7800606da0d6c003035906d6001824e834b000c106419b8006083a0c9c0030335063e0018210831b000c3df418b800627da0c2c0030689060e00183c482ff000c328896082fb000c202896082f3000c37e41758006091a0b9c003047905ae0018236827b000c09e415d800608ba0acc0030451053e0018a348297000c10d4149800630a209dc003031904ce001889e825b000c4b2412380060e0a090c0030291047600186ec8237000c2c141098006227a083c0031679040e00181cc81ff000c0da40fd8006064a079c00314c62582078c003030503be001817281db000c3da40e980060562073c003043d036e0018a0112c10366001813281af000c61340d5800617dc4b040cf800613944b040a580060292066c00301f9032e0018120817f000c08440bb800603fa059c00301e102c600180ee815f000c29f40a78006036a04cc00301b1024e00180d6810b000c066407980062a22039c0030e1501b600180ba80cf000c058406580060aaa02fc0030ded016600180ae80ab000c63a405392ea2c1c66482990085000e001895717ae2552026ca7d166a0a52021ccc902a100ae3f6828880132e744ac8bb30b6e0a02001c95b00060a340fa8a7b04fa09e40d5802b12ba1dfc21284d700aa002411d85350442048c23880e90a2e095c2ef850b122100260018043051a014c0fa8a7b04f206ac015895d0caa32cc5a883130ec22f6c6a18b6318f22f74632800900162e745a88313061a0f042ab8ba516ba29f46648c0d19e22554572827f0dca0adc540845316a22e3c5d88c650076002c026832a80ab000c021828d00a607d453d8279035600ac4ae865519662f74632800900162e745a88313061a0f042ab876117b62e945ae8a7d199230346a1877f10c233c45e380550006010c146805303ea29ec0c88279035600ac4ae865519662f74632800900162e745a88313061a0f042ab876117b62e945ae8a7d084a33246068d430efe21844638cf10c9608ec29a8ae31a62048c1038a6b0a2e07543728911139e0ae415b84a11502063a02acbb111e62be437282f3056e2a0422980550a2e062c045838716920caa02ac95d0efe0024430865519660a340fa800b19e2273c3538d31046100ae001828d0056032a029c003113a2bea021c95b0612)))) (q (q (ReplayFast.packedGroup 6 0x94632800b196a2e745d8805d12b6006c00480c30096018c00480c300320a942b240198032010415f8001003600240618959036a06f40bc8565014e23d401f406392ae0a942b2405d9a6206f405b820906c2155c2f288f3097e2d7453e833118f22c1c5c6892d15020166011801f16b2350c0c64055971a31e4583404b92ba002c02d404192ba002c2928003003e1aec00d804700122f746788cc9004a00146328cb5173a00ec5d881f312de02dc1048b5106c22d8c1898557177e0bc44798b5d009e29f419886e5125a2a042298c7912ea2d246688a0f1a860cd2018c5cf01e1006600d803100220b1c006801b008e2574048828d12b206d4091838b02ae018c00680110006007c35d801b008e048c1c581e7001201545ee8cf1199200940118c65196a2574061800b173a2ec40ff849905b601644ae81ff00460034008801f0036011c09183890032028c1c581e70012015400580910186049c1c683b9077e04ac02581370966159415281bd12f2079402082e080b3279c1f7895b18f206645a8831301720c342ab845b138a12fc6068b5d160e2e344968a8108a6016412c805d054a1592031c1bd02f2029c0df80f312b606640a94031858e25740488959036a05e405880a70b9e06fc28b81b312b626341e78057006101760048bdd16a22ec41328af912ea002c5ce8313061a116c25f8b5d160e2e344968a810cde1db459b80c480b3007c061813709660d8c24884d10aca0b8415281e48097030c146896b142a0a7c07c80270b1d011e0de80c3051a002400b8279035601144ad401b8036011c0b980c3051a005c13c81ab008a256a023c01f0006319435d801b1992009465a80c300162e741468cf1001206940738bdd04fa02dc1458b63034606a41b08557060212fc0278b5d098a1b9415a895b125a2a04229803f1a620254507893d19a101164ae831700d500fe26b82e9118e0a7c4ab8023003e002c4ae8091051a256408a86a7086a10cc31d81b904a611bc57e816f025e09740b8401b82e6030c01f81ab0aca0a7c4cf895712b20a3402a82c70006257404881b5003606644ad401b918e03c400d8cf107c6212c41c884506aa1f0c3e487830eea0d9416085cb02d6203c176818106060eac29182e68037007c6648bdd000a002c5ce8b6307322d4418982f116ba319465a8bb117b623cc02786e506da155c53e833103e607c4012895b0dba158400d8c7912e90106268895a807f07cc0f8803f0dba256a01fc003003e1aec6648bdd0016267c0028b9d16c60e644a3895d02ee2d4418982f116ba319465a801f17622f6c479804f0dca24b41b6855714fa0cc40f88091007e257416683e308c62aec21382c8807f33c45408453004a31e44ba8b4919a2283c6a1833480672cdc062400390de01740238b5106260ce419e8325065e0114019803f19e225741fa800b0122030c1468959036a125c30889d70682000c0048bdd176202e40058b9d061a2af45ae8347189632d41e38cc9181a31e44ae83f5012206940258bdb11e62be40b2892d00d230bc4f383c300820eec0318947016a0192001c1bd02f2016400140699502256c698838f09ae2b2c22e8d431aa60632032c0c312b62b2c08b84db09a21e4a02ec95d07ea024414680c3011a21bc3084059827202fc05240338066256a01fc95d07ea0244061828d00120164188803f0202038a02cc009002e0c3c4ae80c315e60f7a00bc013002e07c412a405581860a9c2b2404f80122f745d8826312b1012e4ae828d037501064ae83f500160a3429282dd00d2279a00dcd31196a33240a88b4915023344229809505de01ec507804f0d7500264aa81490096256c4ac800919e2022414683170b3a0674487400995ca2564032801b12b614f400581e9159a01740e48b63181e015463285b717662e741cc8abd0fb2271402580910cf614ec1468a7b001229240bc80cb09ae26d44ab81af11e62f4402c82830082284c0a388cf159e1b5c32e886b02fa1cdc6308ae104c2295c0d389de80b3024c6988c7900aa3194032895b1492350c02e818f14662d62004c0930036256c4ac8d4300ca14f40e48b63181e2ecc02a8c6518f234c407a85eb0be217bc6788acf161615fc099813d03a625fc5178cb500121f642db897517a2312c0b2828914d607a4566805880bb05242f0405982ca026a02ac1490bc2256c01981490036012c4ac80650a7a015404884d706121a842f9807c80ab25640b082231599012e4aa806512ba256c00d814f010a04ec3ca8a6509ae05e4494842b015a256403c8a491222207c3fe894510b601fc2e782eb0596243a020cb9d0392051200dc1c916c602bc6078055173a0e6451789590b6e2ecc0458b5106262f6c4798bd10876255c36a8955136a2b9404084c50cba016404c81f7012634c403285cf02ba231c6a180410be21e240b4858512b631e402e8b4109ae292400d895b00ca21843bf8a6518862fb43e6401b996a059436f828900360c5c1848cf1145631945358acf01a215340258cc919a1006e4aa895b1492135c63c88c7136a2b9432e86d516a22ecc4ac8d31018e0d341a48cc9125a108405e895b00360cb410184ae817b31944ba804b19a22d24088874f159e177c14689df0269010604c80d7019a036407e80cd01b2026406b80590b9e0194020807910c2046c402885b01ea) (q (ReplayFast.packedGroup 6 0x245ee800d000226d400287a30f4231e400a8b5106262f6c041804f12b202946788c6500122f740058b9d16c60e645a8831317b612fc5ae8b07199219540ef89751a8600ec4ac81b517622b940698b8f00a6070c54080ef08a6062c56785bf01760272002c0051a86008a002c00110c2030c1468959036a00640fb877f02ba06f44638a6d0cca067c5ab81c3092e172c00281e30e060b1442185aa8033000443080c3051a00640cb80e7003d006600480c3051a350c5ee800b173a00445b183990bca12fc5ae8bb111e63324632836d0aae00044308cf1136a00ec4ac8b510082241459a877f02ba231c536815f033e2b3c5ab82bb023e2b940728b2508321894026839f0b8e1dbc2a6809d08a20062011c95900222b94061828d055200245ee800b173a2d8c1cc85e5097e2d74632836d0aae00044308cf1136a00ec5d8877f02ba231c536815f033e265c5678b5705762d441318625023e039459a804d0c861dbc59282b708322a042e38453013a062a00fc665001d0066229818a802b00240cb8070802300244cf400f80f225640838155036d00364ad8125063606ac02b84e90b22003c006800112b206d400884d7151609ea008c8610ee61e8446387c2800725640da81c28003030c146895d0122006424b82bd004633c40048bdd003e006424b800318ca32d44ae80c300162e741468959036a2ec44cf895716c60e640198001035600d413c80df0586275c0fb82d3157a2d7400a85cb03c62b246a18cc90356030c01a86bb00122f740058b9d133e2d8c1b6855714fa3034008800d006600ec4ad8c79163a06545838d3116a22e34535831301362efc18c8974802b00244cf895712b200542e780f0802b00244cf80c3058e255c146895900c200fa000c00917ba000c632800b173a267c5b1836d0aae0e644ab802319e2332400c8497196a2574061828d1762256401380090006267c4ab801f0032125c4ae80c3051a2564030800105a60b0c00a80cf12b60144018802906de1f2200ac0c3003e0b4c00c82c3092e2574048828d01ee00dc016802912b500064ad8015005600244cf8177002a000c012800112ae25645ba80f0804b00044ab8959008e1e8c0528024808f00044ab8959008e09a446340479152182407480f1118e265447e402b98f2000c4ae80910032125c14680c301ee007c0bb8009133e32d40118a5507de00ac5b1800917ba25645d8826318ca25d40058b9d16a20c4c1488b5d0dca33244638957168207f4496836d0aae29f42bc8cf11502114c564866f051a00dc2fc89d700921db41b98b3706e21214062402b89ae0d3a013c947057e2e8c14582cb0346018418088f3097e2d7453e8027000631945d8800917ba002c5ce8cb505a60394011894f150633240bd81fd125a267c5b1836d0aae29f457c82b519e22a042298ae501a61db4321895b04e6000c6328643004633c46648cb5012a1bec015402781e2231c5a085cf03fa2b241348c0d00aa14844ad8c79125a2be44ba8a8104e6114c013404180162e745d8866e807f03c44638547058100ce14681f1035209e2015cc79006500a6175855e804f1f0c134897b0ce6228c6988094802b00540d1807a804b25640da80f1118e05e42e7883d02d603a42b1897b01b9008e004801700460044022895a8047006424b895d01220f8c1138009002e007c011800d004e09544ac81ab036a256c20184d706920bb4060809f094a202c422814a80470f8c04880c3057e118c50380e1021e0f5a00fc0030032125c00f831d18ca32d44ae80c3136a002c5ce828d12b20094011831712b5008e005895d0122006424b828d0186008c07b80290b2229541fb83ef000600245ee8c65173a06945b1836d0aae0e6418e85e5097e2d7453e8cb51992007c119857919e2255c5d8895912b631e418a8975140e251c021829f054e039c1458a8108a6068c33788c704d22d04290892703fa1db459b848b0189009609681bd17ba09f405b82a5053e0a9c5b18025062e256a012ccf10bca12fc4ad8c7901062b945ae897504662cd4015802512b206d40bc80b10c3a1712012cacf14aa0fdc6a1897500862a042298959025a2f74664800b0136060c02d86248047000c00c800917ba31940058b9d034a2d8c1b6855707320c742f284bf16ba29f465a8cc9003e08cc2bc8cf112ae030c146803b17622564572802316a2034c463858d171e256c63c826906360c544ba80530a42251c54084530eda06445a0892703fa09cc59b80950df60312011c009032e0a2c08c81f10036256a00fc31d00162e7401d8bb112b2007c00481a517ba2d8c2f288f3105e2be4290877b115a2c2a00fc0c3051a256409681bd04fa0a9418e801f062e256a00fcb6312b206d40bc80b1025a2f740058b9d007617944178b0b0c3a171200dc17716190066012801f00063194005895d012232d45ce8bb119921aec00d804719e200245ee801903e206a410080b7041234c41b085570bca23cc25f8b5d14fa0cc463c8b07171a24b454080588033007c35d8cc9196a000c63280250036011c00c819716a206845b1800917ba00140058b9d07320c4c1788b5d00aa24b4011836d0aae27146068cf11502114c02781a301860a344ad8c7912ea2d246688a0f008206f401f827c808334c404a40198006007c35d801b008e00245ee8cf11992) (ReplayFast.packedGroup 5 0x2ec400a801f0cde1db200fc95b08ce00044ad800917ba002c5508bb1173a049400a800516a20c4c5ed88f315f231e45b18399157a2d745af80fb169a0f5421d8c4b003a00845ac8d311a8619841588125033606b46788087002e0c1c659401183e206a409f400d92b6057400680790002002c1468959036a02a4055807703ee07c40f980730856007a006c00917ba2ec40058b9d00022a841ea80c3051a00ec4ac81b512ba32d404880a9015601dc0fb81f103e6354c0068d31000a06f44ab8b6300da019c1cc8abd16ba10ec008895b0dba006c5a88313177e23cc57c84c518f20594144802300020a34005895d012202a40f981f10dba04941fa8337065a251c1d680b509ae2b2a011cc6512ea010c21080230356015c06f84e90b22350c0c28a8119e2100c41c88451096193c0eb89590a8226e43ed87d70c7e2e4432c402383e607c44a38427003f135c0ee8c5308dd006626b8075084e12ba008c95b002206ac000828d0016257404880a903e607c436e84d701b50046000828d0016257404880a903e607c44ad86dd094d0036000828d0016257404880a903e2104c0f9800d03ba256a006c001051a002c04880a9082602ac01c8077029a06240f98a03083a127c2f682eb12b5001e03c877f1729001606181a1054a1592000c005001a0004061828d12b2004401187a9000e00940ae895b0032007c1af81f70162005401380bf016617141a08323020a2142013c2a712b60d7c005815d00f21edc3dd80c3051a2564076802f115e01b4033863b13be09d43298215026200a426084b50676009a014cc7900122f740058b9d16c60e6401d8b5106262efc25f8b5d176223cc57c8b5f0106256c330830919e20a5402080690eda0282013c33d02810096002846712b5001e003840312b5001e0a38009002e000400680050022255c18783e700461ee4061828d12b20f5c1ef806f02ea040c07f8947103225ec0c880dd158a001a007c84b001d008e00f8019000a256c1848001018607044ac80b1014e173c146815d10e20d0200fc019000a256c184800101860a344ac81b500f20574039816303820cec19e80f880330014004800d0002030c146827d03ee251c4ad830912b206d403c807302c6135c175803c8023030c0d082a500121592002c95b000a00340008959036a004403c8019062e256405780a7002e01ac0bf401980e610ac000800d000a0044463877f0186100c18b8861051a25640da8179094a135c0d4806b109605fc5e1893f05960aec1724011800a0004430800d082601e43bf89cf051a002c4ac8b05089611242228215128e01bc3ad400580162e740088b630732))) (q (q (ReplayFast.packedGroup 4 0x74010800d0016149428e800901860a3400a827d053e0a9c29183691a6200146328bb1173a2a841ea8bdd0aae02dc55e8b5d14fa0a9417e8013060223cc57c8b351776004200ac95b00122f74005800115422ec45ce8959036a003428b81f700be06945b18399157a2d74039842b03e607c40028c650dba006c5a8831317b623cc57c8b350032077450180150dca008c0f88959036a003428b81f703e601cc21581dd0356017c00286dd09ae2c7c00082d9008a01ac4258839000d008e6788013001a007c28b8959036a00040028c651762002c5ce8aa107aa00245ee855700be06945b18399157a2d7453e8021003a004200fc4451a6100566598cb505ea0e6c4cc40139762002c5ce8b5106262f6c4798af918f225d2008ccc91a861fa40218a8116b20632002c00d001600544ae85230a3a14940488cb517622e740008aa107aa00240028b6307322af45ee8b5d0876312c4ad8309024a31e4061828d09ae2b945d488f315f20594144801112b6135c184812503e6251c00c82eb065a2b2a008c27d012e0a7c15383591596332417580110026007c14f851d0a46256c15383590612049430983f107fe0e441a6810d0191007e257845d05c225ac0228cf1011e24b40344011951e004415f4015801200144ad812500022f740058aa1173a) (ReplayFast.packedGroup 2 0x4550800917ba001463280c3051a005413e82a512b2003400387a30f42029417e8013176202dc55e8b5d18f22c1c4ad831d002225744308b9d07aa155c53e8021003a0b645ac80ff00062b241658d430032007c0c94007800a00444ae886100020b644638006803702441468861074a11540af40118002)) (q (ReplayFast.packedGroup 1 0x257443080d502ea231c3bf87e10666003a003c009002a000c6788aa30356005c002800d000e01144ad40078186002400b801b063a01ac4ad40038016) (ReplayFast.packedGroup 0 0x4004864b12a900064aa8005000633c400082d9000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x46008846000000020004000000004000880004000000820000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x46008846000000020004000000004000880004000000820000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x46008846000000020004000000004000880004000000820000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 59, 86, 103, 107, 122, 158, 173, 205, 206, 210, 215, 219, 229, 230, 234] 0x46008846000000020004000000004000880004000000820000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
