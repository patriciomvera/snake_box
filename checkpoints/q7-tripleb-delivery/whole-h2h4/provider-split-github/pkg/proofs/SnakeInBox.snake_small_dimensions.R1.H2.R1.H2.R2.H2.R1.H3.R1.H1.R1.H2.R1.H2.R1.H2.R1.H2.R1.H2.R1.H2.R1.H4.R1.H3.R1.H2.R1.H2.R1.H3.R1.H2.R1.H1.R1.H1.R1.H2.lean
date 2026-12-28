import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d633c6588b)) (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21d432855) (leaf 0x139842))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea35469855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd259d338)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd619431843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7)) (.fork (leaf 0x17a2744681d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba3344e88d)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43b839) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xba56d236)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda19426845)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd9dac248)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda19422825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12620c09803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xca58d240)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1288a0)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3446688d)) (.fork (leaf 0xc21742a81d) (leaf 0x12b826))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6565234)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10613f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15e27c4788b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x109153) (leaf 0xd5da4346)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xca18c22825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x10a139) (leaf 0x79072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1d239462865)) (.fork (leaf 0x20220430841) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc6d8623e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x107145) (leaf 0x17e2ec4f89b)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2844e88d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbf57723a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2a853)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023c4778ed)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15623c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe214427849) (leaf 0xce595242)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x10116f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1422644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba344668cb)) (.fork (leaf 0xba16c2681d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62744d893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d432835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219c32849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1941a825)) (.fork (leaf 0x340380600a113826048020) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e2444788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd45a1246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66891)) (.fork (leaf 0xea1b432863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x6604c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43582d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ba3544e895)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xe0dba372)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de344678c7)) (.fork (leaf 0x1be17c2d84f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f47d8f5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbd5732e4)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba16c2684b)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdbdb035e)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469853)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1922a444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x121812)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe6dc6250)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1742a81d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x106a0b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb8569236)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x142854))) (.fork (.fork (leaf 0xba15429845) (leaf 0xd7da8248)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466851)) (.fork (leaf 0xea1a432825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea394628a5)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc8589310)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e27c4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe3dc037e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd619c32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2f44e895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc157b2f4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c440871)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x14227c48821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d638c658ab)) (.fork (leaf 0x19a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x122894)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c437869) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc758e3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe95cb252)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c6588b)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x123816)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be33c4f88f)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe05b9370)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10ea1b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e434859) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbc5712e0)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde19c27847)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xdb5af24a)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15226444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcb58f240)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe65c5250)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346288d)) (.fork (leaf 0xba1542681d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0x10914b) (leaf 0x11b806)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215429815) (leaf 0x124818)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a233464851)) (.fork (leaf 0xda1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc758730c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x13683c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac578ab)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe35bf24e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842c851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2744a88d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc05792f0)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd219c32863)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023c4768d1)) (.fork (leaf 0x16625c49883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c69893)) (.fork (leaf 0xde1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcf597242)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0x10a16f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac728e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22644a889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x129822)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1742d81d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b62744d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xea1942a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5563234)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x15629c51883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd55a3246)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c64851)) (.fork (leaf 0xea19431845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x102139) (leaf 0x6a054)) (.fork (leaf 0x13e26c4781f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043c861) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0xe21b43282d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee35c5b897)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2744a815) (leaf 0x1458da))) (.fork (.fork (leaf 0x109159) (leaf 0x12789e)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 14 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be3446784f)) (.fork (leaf 0x1be17c2d81f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11d80a)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be35c69897)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf61ac2d84b)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdc5b1360)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e6354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x13623445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcd593242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1b235c6a8d3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe75c7250)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742681d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6789f)) (.fork (leaf 0x10a177) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb956b236)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10210418821) (leaf 0x20230440841)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd8daa248)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466851)) (.fork (leaf 0xea1b432845) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea39452865)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x120890)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe45c1380)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xce19431823) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d6394718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023f44087d)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2744888d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd159b244)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c437831) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb155b2b4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xea5cd252)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1742d855) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1422741081d)) (.fork (leaf 0x14227448821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10e18d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd2d9e33a)) (leaf 0x3783f0600bd1742d05603c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619431823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x87)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17e2bc4f88f)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe05b924c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 9 7 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc217c2781f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x10d19b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbbd702de)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61b43584b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1942a845)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23bc758af)) (.fork (leaf 0x16224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba15422815) (leaf 0x12581a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19224444809) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcad8e240)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe5dc4250)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3446684d)) (.fork (leaf 0xc21742681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb6d66234)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1b434865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc758723e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43282d) (leaf 0x115623444))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2dc578a7)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10e195) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe37a)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2844e81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbfd782ee)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x20238440861)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023c4778d1)) (.fork (leaf 0x13625449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b324a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1a433863) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15626c45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x108a0f) (leaf 0x138840))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe7dc838e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb4d62234)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3646a855)) (.fork (leaf 0xd219c32829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x10e1a1) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd4da2246)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0xda19431845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x6704e)) (.fork (leaf 0x1be2844f88f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11f80e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1be35c4f897)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x108159) (leaf 0x12781e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2744d81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbdd742e6)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbe16c2784b)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16228448889) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdc5b124a)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f89d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x11e23445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121892)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63ac6d8cb)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe6dc638a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3344684d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x108177) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb8d6a236)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e27c4780f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd85a9248)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234466891)) (.fork (leaf 0xd219422825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea39462865)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x120810)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17e2ec5b8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe45c124e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xce19431843) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x20238460881)) (.fork (leaf 0x17a2744a81d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e440879)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c437851) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe9dcc252)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1742d84d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235462855)) (.fork (leaf 0xf21a433865) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xda19416825)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x123896)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x4f01e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc4581300)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43584d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de33c5788f)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe0dba24c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xbe16c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x110a1f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbcd722e2)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xa213c2684b)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdbdb024a)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcbd9031e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3ac668cb)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe65c5388)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x125643484))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb7d68236)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x133836))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x124898)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c234466891)) (.fork (leaf 0xda1a432825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3b472865)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe35bf37c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e470881)) (.fork (leaf 0x13a2544681d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc0d7a2f2)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde1ac33863)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a626c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12689c)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433827) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x122814)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c43786d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722844c889) (leaf 0x149862))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a844))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5d64234)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea35462895)) (.fork (leaf 0xe21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x620bc1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xd5da4246)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d432863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x105139) (leaf 0x6b056)) (.fork (leaf 0x1be27c4d81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x20220438841) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc658523e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xe21b42682d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x14227c4e89b)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe25bd24e)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 14 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023f4768bd)) (.fork (leaf 0x1422744a88d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11d88a)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1a233c2884f)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb224a)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xcdd94242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22644b889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe75c738c)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc217c2d84f) (leaf 0x12c828))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43b869) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb9d6c236)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3182b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba15426845)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x12223c46889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd95ab248)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d436865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11620c05803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc9d8c240)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc35867) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x128820)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1c619c32863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x85)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43584d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023fc4087f)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdfdb824c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e636c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd1d9c244)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13e2744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeadce252)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129e5088a32893b293c43983df13fa0f8439f81f70521125e32b8acf0cb111de52387950c06195a23ac1d9052111ce38a87130519118e34f82250839118643b828c88bf21144238a5c88bb075c148445793ea27e452e445588d62a8c2364453949e22ec57888b4889f292c41b8ae51069113643f87150c1216e2224c87d051910fe4d584378fce26221afca4b06be2a941ad435f86be292a21ac71114a110ce2138a4a885f179c5274423850609c220ec71107bd104e15083c50a4d102e3da881e85ef0bdc178827a87fb119c23780a309120a3a1f0c8b3043a22e21efc9fd0e710f76522807f01950f660ed827087ab27b44f883ae87a3291404680ca879f21244218290879b244c4908a5c8797230c4638290879303ec07e828e874f20ec52543a187160e2413d439f948a10541cbc081018d0e4617d830c8123291420a8091018d0e3e1b2836b051d0e167458e9a85cb0b94686438385ca342a1bdc2e51a110dde1728d0686ab0b9468242a7854e30aa1a9c2a718510d461538c26868f0a9c6124343854e308a155c2ab18390d061558c1a867f0aac60c433d8556305a19bc2ab18290abe1578c00866b0abc5ff4333855e2ff2198c2af17f50c861578bf8863f002c5f842e185c22e7a18dc2e117390c661708b9a862f0b845cc42b385662dfa167c2cf16dd0c561678b6c85a30b445b042ad85a22d7a154cb5105520ab45a1431385522cfa186c40107e10bb63758ac70dd10bae30c8a1d0ee50ba633a867714b90b9e0788a4685cb34040008d0285c71d1c3a4874b0e9a0a4442b885b14b90b764a2894705190b2e524832500b60cb215fcb7716f2024a157cbf5052e2fda155cc110d3e304a0bccc2d02f230ba153cc1f05363082152cbe117be2ed45418bb680172e8c00582df05c22f6c1528b8f173e2ebc00582e105662f6c1528bdd17862f145da8bb717562e741718b8c854b2f345e58b8515022e1a005c2e505ce0b845d082df17260b745c182cf16ea0b2c15382ab055e0afc152800b1d323a5c582400b80162c4a152c2a516410afe15f8b2a855f0abc59c42ab85562d22153c2a716b10b2e1658b6685cf2e8c5d942e585c20b7c1598bc717922ed45db8ba3175e2e7c5c882e396fe2ddc53d8b7885530aa45968293165d0aa61548b3085c32e5414c8b9685bf0acc16e8b8085670b7c17082b3055a0aa45a98b55169a2d045a18b3d1662057c59742e185a22d8a16fc2cf16e10b7616e82d105962d9216ec2cf16e50b465ad800316b90b3e5b4829516d50b2e15382b316ad0a9e15582a7168d0aae15782ab166d0abe15f82af16510afe15f82cb1d2e3a5458142cb80162c4215fc2a5163d0ace15382ad16890a9e15582a716690aae15782ab164d0abe15782b31d2a3a4c58042b380162c3a157c2a516390ab615382a916650a9e15582a716490aae15582ad1d263a4457f42ad80162c32155c2a516350aa61538b2305520aac7478e8d15f50aae0058b0885530a9458b42a7854e0aa47488e8f15f90aa60058b0a854f2c64152ca411629002e51e8b068013002455f800a8547002455e800a8543002455d800a853f002455c800a853b0024559800a800f002454e800a800b00145368006853700145358006853300145348006800700145338006800300045328002852f00045318002852b000453080028527000452f80028523290c51f8a58851f290451e8a56851b28fc5218a5484f728f45208a5284eb002c51d800884cf002c51c800884c3002c51b800884b7002c51a800884a728240054251940e002a127c9b1001509363ef800684971f74003423f8fb6001a10ec7d9000d08663eb800684271f5400342118f5e000a106c7a900150826355800683fb1a9c00341f78d46001a0f7c6a1000d07b6346800283b317ec00341d78bf2001a0e8c5f7000d073e2f78006839b17ac00341c98b6e000a0dcc5b3000506de2d78006836b16b400341b38b56001a0d8c5a9000d06be2d38006831f1694003418b8b46001a0c3c5a1000d058e2cf800682c315b4001415f8ad6000a0aec0070ad200120adc0070ace00120acc0070aca00120abc0070ac600120aac0070ac200120a9c0070abe00120a8c0030aba0002097c0030ab60002094c0030ab20002093c0030aae0002092c0030aaa0002091c0030aa60002090c547001104162a2800881db150c00440e98a820022072c5210011038628f800881bb0bb400240d985d20012068c2e700090316172800481870b8c00240bb85c2001205cc2df000902d616e800481670a9400040b185460002057c29b001102b614c800881570a4c00440a982c60012053c161000902960af80048147057400240a182b6001204fc159000902760ab8004811f02d400240898166001203dc0b1000901e6057800480eb02b4002407381560012038c0a9000901be053800480d70294002406981460012033c07500010196039800080c701bc000406180d6001202fc06900090176033800480b70194002405980c6001202bc0610009015602e8004805301640024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17402a80f6880f09a4548826c8547101c15184c70a5214f20b2c29b091605140de813b02c91cc63d18009135a24d451940f181e203d21f0c3e1149d13462688a4a816f0a6405b4007800e1eb2397c0010f610a861508a0a8e5b00143f0472b906a292a393c2a30a79032e0658a448c8b19145224725916a293a38dc8bd149d1bee00082b08b63000c2d846f5853a24e2379c82714911bae4128a488d9320fc52546c5906e292a361c83914951b0614b812a8d6f0a5403b40cd819a2912063c0c7148903260648a44864b0c9452446ad852600aa191c32314910bbe00282ee8d570a6c0b2406d800601b2347c2970d1d0d661ac8a4a865b0cb4524432b86562922193c32714911aa640e8a488d4f207c52446a5854628c2351c82314910d861b08a4a86af0d5c52546a19172293a346c8b3149d1a2e4e98a508d13275c5284687801228ca342c9cf14a119de4ec8a508cc32754528465d93a22942077c0ef148d196e32e8a468cb30a542dc46578cc2291a2a5c657148d124e32c8a46891f196c52343338012152a18cc48f0926296a168c33306322fa45f58be117be0a9433b831917d20a945ef8be117d619b45e68bd117762e8c1684677948a040c5e58bd117762e8c1684319863219dc342831917460b445de8ba5062e174c15f8315055a17d41898b3b14e22cf2342c319176e2eec5d182d08cef2ed45dd8ba305a119d60ed865f84fe09ca32acdbd0aae36fa221c44304f503ce0798a468ca7263457389848beb17d45a744d989b2397a327c4d91cb90c6618c8bd6857f0afc5bd45d38ba62e2230fc2fb05fe0bcc30f89848c9b2084524464b83c6173a324ce3b09da38f2323c1ff1512080a320cd7706da35e22e7c2950716173a31fccab0e9e32b231ecdbd119236fa061ca49064a030c193463b874210141fb46378df2074c1488005051d18d6673828919c918ce65c8cab153632b2317cd77109635e2194c329149118ae0638a448c53292c41e847f0f96293a2e2c3cf0b8a0a42313c9e713c22972312c9f1058e119a311c3f515520fba2d3ca4b05e6109c2d34621935616044c2461f9356292a2fec2c70a1a119a2fdc2c3091211aa2fcc5e507bd0a2614487a1148d10a62138429148e179432b45f782ee09a22baca49035e06d440e435d86ba292a18fc6bd0d7e0a3216fc2930ae90ace35c86b105190abe2438454855729243f38999104d0a9e6bb837d1af1002e2fb85f9054e0aac1678c0f055e002c5d182b317560c7c1528bbe80170c7c15282df17862f640058bf28bf305e461c45f79876312219ac179186d0b3e19a85f706322f6416782df178917de5f7831917aa2f2c5e68bed17c22a145ef4319859e2f045d182d185522e9a167c2a905662eb2154c3190bee17e416782d10bea0aa22fcc2bf16f917de2e98b8a8beb17d45238b4d0b322d2a2facb4b00a62d322f9ccf3000e33d22f8cd2f000a34c22f7cd3d0bde34f417f8d3e8bdf29242f78d3d061634fa2f7ca4b0fd634fa2f6c5ed148e378c2168de48bdb378c27c8de48bd738c426b8e32863739ec1518e7c85c33a0c0048e8485bf0acc5d882e10ba60b7c5c742b3863617ac15f82b28bd7174c5c645e9949e17a469182db1a4117a65258d210f96348a2f3c43907f9174e5c2842f170d17465ef8be10d0619fc14845cf810601da2e6ca490fe623fc2bd881e8b9729444eb89d910fa11ca2e4ca5113d61c0c4eb45c58f76209a2ddc74b0e920f3a2dbc98d15d2261a2dac5ff0c020a322d9c7e71332262a0e8ca470bb219640e8873e892338642488e1a870f1b940f781b70521075e52381cf03ae19620f7c6e103de1b921c0c38707020a3a2d7c7990d3a1b822d6ca51139e2bbc4eb45ab930e2b544c745a98f2a195a2d3ca4b071e0a3c023835e8b4b24f449f828c8b47291c32d81cd0b43199c148459f884e0fca2cec53507e5166e3248a448b1329f410044bf846604e4101403787920a3c01b80ce86ff292425f837f0659160e0ef80768b031fec400828c8aef131422084668ae711a42b8c48909160a3a2b7c4f9148d15b642a885f05210736523865b039a195a04ec09d015211fa2b5c235051d15a604680c68acf143c166895b08d1135e26b899d1491159609d84548ac7122c09d846c8ac3120c545847c80a7014c2ce8a4a8abf1a143438a5c889321fc224455d8c0a23ca2adc7570ea229722acc6e915861b9a2abc8d711a20a422aac50d075d154e23089ce8aa322dc527435b86b6292a2a7cc6318f115366558239195915264968a4e8a8f176439f4545958a19822a1c8bd159622da07ac0f5148d13d627a82908a8322f456688ba8a7f1a7439c453b8b761132293ca0d08bd1496523828301ed14864288520853f391414f8e468a472a6413445218cd624e228fc0f7148d03c65238a7f01e114761f98ab107dd146e6ca8da68a3337b414e8dee8a2f26ac4c844fb9cca13ea27fca47050603c227ec87310f60fba257c4af1cdd13ee2578e6c89f324cc52744f78fe2207a279c4f30cb913d6524821304322072279cac30cbd13c649b8597092d13be2ff85b889d30ecc55183b489cb26ac4c444dd93162be44c4448d9c32123470d44d99cb2143c72d44d1907e2b1c41e44cf9492207c572881c895f39a41508e6a895b21e416e4497892e291a254c7190e2e0a32230c87908c1) (ReplayFast.packedGroup 6 0x165c523411597c22f7c08a811b051d242e347828c920f241c5234691851a1a443474907850603ba481c74d14b924066da8dc491f737146e8438782ae054c0c7838691df109c5234827809e209a0b1c1af02c6124a475ca4b149e1f1c38d824d0d9122a645483cb0d41239e52583cf05221f1c36448a9949e2b342ee88a891cb10141f848e38f7a1a8a45cc8b9149523867028e111c3d237e14188dd8bca291a46dc3c1051d236614f8383095e17b419a84fb06a5235e2428a5a91a7063c0da849291a31d2c14848cd850a296a464c27f148d22f61fa8aab07e122ee6458c9e917322d45718a4b0b1e26ac1d348b78c9a2b7c35148b59496163c4d586c288bb293c52385e50d420f8422e865a91671d2c39f42ab94920f3c14887bd055522c63a585dd0e7d229e523892d114d22a652783cb05221f1c38d48a7948e17942cb854a914b170432c48a1880a0fd244fc09501e915e62bc82de913b1a6c3a48740891f195c565848e83631a9c0d886f29137291c33285db0cb522662f08658912f1aec1344895851a21a416f488f934226544c7411f83322a1c0cf411d823e047452d48878af60b7a434c6b30d5e0a3242fc17304f5215613e827290831cac3618219070d20fe21e843b04f520f601785689077252452848398d6a26ac4c24837864e2a8419548358f6e1cba2e2c5c5149120ce28786608b7317542dc444383c6078440444418882110a2b4c569148920c609f84d5058e17f455a8464904f00bc0b586ac904b04ec0ce4823949200cc40c414982921b02410c4d5027e207e0ca8a8f032d20760de81c1051d206e04683ae9033292416384d50649205e13e816904e5066e01c81c10335203e09981969017184432c4809861e0c4413d48079582291401e87dd018e02323fbc94112860a323f0c9410fbf1f2439741e783ce04cc0fd47dd882e240452447db848e07e21b6c85506da2922066ca45019a29e406447d9948a04543ebc08701951d866ce8db28ebf36746d747579af6363a18ac3151acd1cde6a88d668be735446b645ef8be617ba31bccb1198918d66588cca8beb13e464d45f1990e326a2f5cc8719410d0e1a18c7882f305e462a45e9987e31522ebc179189d174e61f8c4e86ab0cf431a8d7c867b0c542f88d68862b174c18a833d06aa345a2e9c5e91aa50c562e983150ebe336a2e9c53b0eae331a29dc5210e6e32ca290c4f90bea327227cc4f90bd6322227cc3430ba631ea1a1c3370686319219bc179066e31420bcc32102f23102015c00f001a0a4c02682f700550a76482829d0a4101de14a808103d601da277c6f1039618da26cc8790b820a5438585e109dd118e14a85d70a750e16217828908c50aa61548760857f0aa45e882bf09f22f9a190c2a906420e145e9429f853e13623eace151c491f4e70b8e228fa3385471147cf9bfe382a3e6cdff1c111f0e6ea837a8f7f36ec6e547b19b72372a3d7cdbb1b911eb66dc8dc88f5736546d447a99ae6361a3d3cd751b0d1e966ba8d888f430d446ae42e599a20b923ceccd305c91e166548cbc8f07329c65e476d995232fa3b2cc811925002e0058c708ec7002c637476197a20c82154c76105522ea23b0cba517790b8673982e086a739c417043419ce639da19ace711ced0b3e1678c5886270b3c62b400b859e002c62d42d18626310a167c761066a0d4c1a082d1059e30323b0c313188d193e1898c4485c339d417044af9cce12ba26cce5509b117b6728864e853f38b414f43839c560e0a1bdcde106f50dde6ef83768a33377428c85ed1bcd146628c8df08c6b35942f8c5e91a9d0d4668f8350868f34741a3433f9a320cfa2f7cd15067917a61aa85ef0be2344c2f48d248be317c469945ef8bde3502172cce305c90cc66708330862f337418b45f399b20c521aac75f06aa17cc66b863519d117ce2f98cf68ebf330c3abccaf0e6f32642facc850bd731dc2e9cc610687313419bc17918790c865f282be82f313e40bc8343066e301c5f1832082f305e461844f9979e0e165d28bb8855b2cf4156431b96760ab2170c38505c20c6c74042e185c23a221c2c38509f20c6c73f44f985c23a1a14fc29f1c8617ac71c429f853e39321c1c3831c8217ac71b4383853e392a1bdc37b0bda37aa1bdc5191be90dde1bb85ed1bd10dde28c8df286a30d441bb85e91a590dde2f88d3a86a317bc6a44347868e0d442f48d2a86a317c469c43478bde351a19fc33f068e17a469443478be234da19fc5ef1a890cf619e833f0bd2349a19fc5f11a690cf62f78d4285cb0b9419e863519e10cf62f98cfe86630e0c198863519dd0cc62f98cfc862f0dec18b863519d90c5e2f98cfa862b0ddc18a863519d50c562f98cf886270c4c1a882d118160cfa189c17918690afe15f8347067a0cc460442bf82f230ca156c3170ba60afc18a82ad062617d2218c4f9148e10c4525892f149d10ce3f887f70fce10cc1f74583852a026c2c145bf827e08022dcc2950b7e16e239ac29500fe01da2b7c9eb13e20b1c237442d8e6a10b42b7473591ca0fd2399c5b7131a13b4525412b852e10f409a812a8c4b0a5404d80768b1327ac31244bf846604e42c484be8acb07a413f8535030609ca29ec48b0ac90ac600082bb08760ac2253c29702fa052c09540098012129a278c29509dd131e2788a46889b0a5422640f7948e))) (q (ReplayFast.packedGroup 6 0x3fc0808a5a94cb050c3604a1b9c1a1f4414f84af0636384470f83830bda13ec50d8a6495df0b0c2324aed80f601cc0fc490f827e1f2e01982db82ea065a0fac7cb05b6292a0f9c1f503e6119a46cc2a5064228f45e54835874223923e1c7f710691d46482890f14b90b261648a488c9f0b34534872e86370c6c46c46498ea21f0a28cc7510a3117be324864e8a7724642f7433f92320cfa156c649055a14ec665434792320d1a3d0c9190f410b4632482d082f30ab43248178859f1924167433d8c922464156833c862b0ab43248919062917d632482ad0be9148632482ad0a410d56156864912320d546c745d7855a19242eb49ef855a192429d8cc4868719241568342866f19241568336864319241568320854b192415682a489f3192415684f919411d960058764853f0c6c14f438386360e0a3e7c9ef0f9d1f364f787cc86ef1d441bb437b8ea2375c1bd4aeb93de37ea574c9ef1bf92b96303860b05191a9648786a495c3181c30582dc95bf05343604ad78ef22afa56ac28f0ae20b142344059832e01640ce417d82fa05fc13d44a5894a135c26e4ad18c021ae444349978306061413d49939326265c52e45a3948e055c2c585a2959312e47134ac382ee065a55fc7950d6a1dca55ec0c5051d208601d8820957729142048ab98062031a55bccab048e32b2559c5391432101a554c2f905fa09ea552c08d0a1a0eb254eca510e222a664fe8684952317742a84a8b82e209a2542ca1910712a0e20284e88cdb2f843368bde950314d41c8436984fe09b21b3c36706d2296a53fc91f11e529ee09f8a7a934f14344d34a7b807613540d04a718c8235ac537cd4b1aa929b66bf8d810c82352c39b4a6b8e762b5c39c4a698fc61fa41464a6784d614e42d6498b8fce262a3b1c999131d0c4e218891f0a39002e32487630016273c625400b8626002a4f7cdf7107637e2324cc030282301218dc649149626ac71e42ad94ce0ab44f78a450afe0c6a533ca49063600fc15647519bb637643a88417882e2912532ce7905c1298e30985df0cb129861418556946f05fc51b8556946b05d451a4a5f82ee138627084ba94b30f3c2b6835e94af291401780c694ab00bc2628a53827e065a526c69b0de21ba2022c045005a1ab2412c1bd1049290e522883d126d290614682b3147f185c2c882de947b2f840818bde9477291c51cc6130c2e0a3251bc18b005e069408f4725849a08643924a35809a062a519ca171276276a38dc24d04321c6a518ca5110e622ca0c5c02f0d5905860c581b30925057e0b0815f0a9528be32d81870a9522ce52889fd121917662ec88b2945b19a43358a5c9457292c4d5859705662102021c02d00861ab2514c4e3097526ee4cc89ba944f292437586f30afe135c0cb44f18bbe13c2512c98312fa1a12511c18114170a0c135499d949226743264a09857a2442503ca4b1356165c395423f8c9a08fc35346978afe05d43564691851a0acc34b869092230b6437d44179222105c5244a05948e163433846e380661ab2338ca470bca125a0fbc1f70dc519be338866f14b927fe0bb826a91c729241e788e3052127ce053828e93970dcc147495f813601da475c9f912bd073e34688eb0e36073c148450f949e27f42f2868c898f101445e83f514a2143c203826d112e272c13f84c6934f02344d344c7949626ac52385970dc21a7c218884103ae0a643958a4f098e1f2c2ed86a10a2a27cc23e49cb949626ac21889ca93e700d42b849cb9496293c4ff89fd03b2272a2a3ccab0eb232b215fc5070e4d0aa61e785bb0a8d0a9615482a5057d131e5258431148e165c42085db098e27ca4ffc1ef0b2e291c13f89fd136527ce2498673019127c617e82f9126d27be18d803d055927661e788b693af35fc4eacd551ad5274e0b489cc93a3032c02b80c6939f31740e28c5e939b0a3c40e8035023d272e42088eb0b1e0a424e4c9c711cd07660ec8a4e938f292c42488b893870a4c13d469185ba1a422a1c543149d120623e8aa5090127063ae8290937f02142b849bb89ae25ba4dccc5d0df2317a4dbcc83191526d634d86e904121d0a4d9c69b0e82082437449b1805e047a4d3c13f03f525de141826a8f6b25143da497599561d74656496f827e11b24b4c73f03ee1ce24afc9a700111ed63da872e929309e414388d68a1f143c45e840492870c24181827a8a1f143c20483f105fa0be449b450f9496292428788491172293a4a0c1e903d609ea49cc27904d524de0f081e304f524d652586c315c60e9a499c58d0d85155e0b4826a8a1f294428781db1492155c21888a08aaf293c4fe8a4b1356155c0ec88e69253366c6cf492598ba1bc462f48d99c1a12343e88e111c3e236248ccd0f059a3442454c8a9149d244e15e827a8ea3376420d8dda83b3177435081d90e7d155e52589ab13fa002448689130d36178c3a082510ea2082437482b3128a1f2434285270d91143e49981db14a2293c4fe890d0862292c20283f10a1e293c4fe89191151143e28785570a1e293c48a8a47050607840f1808d04d60ebc0bf89248aaf02341d98557125124ce1fa840491af121c46b492f8e36073c34649298e361a843e385dd05212496058827a9233293c48a8a47050605a4135491392260f7a48ac9fd0bca17e4489c1f70e7d24363308af90d15240e3a389028237) (q (ReplayFast.packedGroup 6 0x2fd64d582b313212fce02586ac97e3291401a80cc85ff26ac17f4bef809e1a5a5f6ca5113da21943454beb948e01444834be9827e24dc04181fa97cf294450e88730d092e5e30187790ee52d860a881290b2e2e5a49fc93f16c12f9609e848b08d92f8e31e8dac936f32e4319863f136d2c4e135852316252f7628681fa97b714444f581fa97b3135c4a5883b08cd26d64da8acd13652db63ff8b6c97af165c3ca81ee909f35dc4278d78914f229c3cc8a4697ab35dc6bc82a713952f4e002829097a302140674bcf8bc2152a5e4c2370462296a04cc09916a129de35d826886c3292c1b08a7706b92f1e4ca89a313212f16384870b051915b66bb856d1af122e61c388b89787183416e48c9919209b25e0ca510b8e1a125bac5110d112466528893b142e2dd2322ca450d0215f432242cf92320b3c54a8c52859f0b3c6354a9598ba317c54a8c4a977f182c4434bbd8fee242a5ddc1770ce92b7e28889e9076519e633986790521111e29a851c83bb07742238ade977302340fd8a97952e07e25d9c03d033d2ec602a8029033d2ebe52486a3100e1bca5d6c5e516612eae144879104d52ea62f28a2e974f0fe420683ff14b50ed605a80bb07692e9606e80d107690e5e522839704f50b5616a86fa97431fcc2bc46118c22185414641c3838606fc52d4b9f8b861962478c8f102320fc25cec28f0466022c5a68b4f03fe02da165ca4908020b1c16545238a4609aa5cdc427128614725ccc93704d12e5e15986e090ab076c42a4b958f22180c32d4b93851209f439f4b9194320c7c3c886030ee5166621883f280a716640298a4683eb07d4527487b811a07ea2e3c87b149d166e52285c70cca166a5c7ca47125a19c25c6c20114fb29f41014b7590d61e12574ccab048632b254dc3b514fa0eda401c803100a11ca3c2c9e910b91db63c2876d195632b46518a9b192d2b7647b886b11e52176528865d15ba19da3e7c6110c2a0b72253c137094d1f366bb8d790c822174524437b86f61f3a19fc37b0f990c5e18b833e92330b3c63647cf95d21f3a1a8cae91c0d0d1e1a3891906a2357a5aac3471ab5280e1a38d5886ef374c1bb49af9406293a276c4ed135e292a51dcb2704d60a0c51d4443888607ea327c5a516e90b260a889450b02193c164872e8f8704bc3e14b1f926e09b256bc60315ad2c2629a818110a9282618183891411206e286881a801326a400449118a222c7a2d1c1550b451ed63f787b4912f1ad444b47e190ee1f821e8ca45080a0f42182c30512212b463fa8ad090eb012c5aa449190ea2c22194ce191c36124419448eb925623aa45bc8b714911c1638285d50b7a202a41bc837149117a62f785e8889b170c2f1844c8faf1f5c522490d921a29425c5c28904fe29aa5c4c80510060a325c3c431123e0fd25c2c9ed0cc12e0e4fe8660888b1114223827a97031e3c434877296ff27a45284b7d827e07e22a0c541149d2446222891096f737441bb4b798b02292a5bbc5970dc12dd614682b30d3a1bfc5b04b7385ba1a125b5cb6b14a12dc649d89e90ced2dbe5258289050626ac1598b6d8b2a21025b5c86513da2da638188b296cf293c43289fd0d412d9641f8a0904f52d8e4328a5096c31a543474ad18b222b42515ca4b1456281a5afc90d14a128ae3e48a2a96bb0a241364b238e062c8a292ca47009614925adc42707f129d652380f314ea03d25acc5a50b55192632487cc96af35346aa4b5582d6062a5a9c3370686153c4e78c4a96a3291c0798a770a3d07fe034806f03fd2bae6e0851995d6373c28c44ff948e014427f4b4f80f2023c0ff4b4d80e601ec0ff4b4b8f221dca386c70f0e1a0a325a4cdbd078e36fa083c021003e2f845ef8115020e29143368a46968f179452748fb9b6a23ec1bb4b45949618bc5244aaf9aee2abc6bc46c38b2e1b0a5a1ca47124e152a47cc8f911e52d063f384d7131d2cfe0cf8a730339040e081867f14892cf62ee875d16771cfc569873c914b122c0a384808fd71c042f188a48bcf18242e087010bcd0c2e0b8817504f50bfe159898482330c2c17f8a4b0fd62922089c8d7022604642b84b3981b20a3a59bc1fb00ea080259acc970c7e327c65a4b338a1a023410248d9948a2edc46c48e187062ba447047a380d620722b5c03503820682004c7a3001108ce119856a907b2914202883d14892cc6517896908b92cbe2f1871507bd2cb643888750519179e43a85e30cb10c060c2800d060200c454f43198a1a0b142f340ff81fe040418c83c88c6732ec3198c97193d13ce2798a46953f1ab413d44958a8e25d41484329892a296a193ca4906522a7c193447592d21cfc23a8550963f27b458f4b2b95d23812594ca9f07652c9e30e861b051929e61628a78964b1c6c2684b2393fa276a53cc3b714f20ec2590c2c5051d2c7e20a808d07652c763c887389637011c0784b198076065a58bc13703f52c5609981fa8fdb1fb43974b1385121d02588c13b091611c2035c2e700d603ba587cd61149635fc6c0862f1a9a1cda586c405071a22f20d8c6f3036209341484b0b8836033c0464b098c26226228aca510a2a293c4398660960f031c03980c8960b14d44ff41cb98ba317c0e581d3051d168633285a09607292416384c306492c060cb809f03312bfe0fd80a103fd2bf652482c106592bee34f847c95e7) (ReplayFast.packedGroup 6 0x10041fb4781941a266c3c086a499bb2aa43714cbf8f3232fa66dc57108dd33665f0810b17bd1d8e49d8762990f2f845ef8c87022911be2378a8708d1335e14182728293059c0a44cd5807613542048aa9065d334e21783c901e5126e5ef810d0935334614d8bd48c6f18dc29d4ccd800a19e2665c30b04d1332614580ee993b1ff457a41bf837e06625d1c3511c2118de42c8636909f2ed461d8c9d0a9e00145d1484d9aee35e4427884c961f31945578b0e998f35ac64443d984fe0f62662c279198724dc1394c45988a153465a4cbf8d3a2d8261bc03b186d045e08b8112997b0c2451a4cbb89ae2a22659c2430d5532c64a284730b860b72657c2dd19530acc3294ca7948a122c07f89be8f9713543e54ca1999a0cc259cc0611671319e6338c6095eb262457a8984993b2ed45228c3b0a9e2d4c49285d0993705c40a64c9986ca2bf264ac93703651e16528893b0f09324e26a8aee89df13bc62f4c899afe3192643c29b0cf1321601e803b0d4d171648485c48933126470d4c818a9e32325eccbd9131131fe0ed85be90b3153c2f847cd9aee35e43e6885914b931f66ab8d6a98f735fc6328d9e98f3082c10243739aee0dcc6bc46f98df23192533c27103ca299a59fc169167d125632b8005092931de62e8c5f03960a643604c45991a311263ac0050ba1311664b8b35193e3112639c295056531c64f489da98df023c1024c6d99920c5a539c54f191a327a4ebcbb5148a291c5e5866d0be9126e0878a5a86570cac524423783b6140c11b85be865b275c632432b865a29cc19544998932126c14745c5879e17125d0c57d0c9926fe0648a45006a26fc06546ad80621ab23abc58717410cf647b87f111e50c5618a833d0eae31ae3208d4a8083291c52580410b2e24b45e74c2b881a1c9a614c7370ead0c965248409064926463f88990959f0b742d64a2b9496291c2cb8acf125a30a42ff8a2a9853176c24944f188e613c24efc9df16bd3066389868f8d3a1a3a548ca4f118e2a42454c70f11513036510878f0ee52e7e0f2871104d1275e6b18a4b1492353432089d6870f0e1c45a493f8d621a7449f48a98bc62e7a3efc86111511ee63dc87de808301045254acb93321f9c4c84a6d98762d4a37ccd631496355c6b58a6c8b87170c27846f18b160a42360c6f10df20a420eec13303b9195e6558c251959168e2d085a30b162b2c32b40418b0201020d9c1330d81061e0c381b30dc9171645b857d0b890826526819c83ef04fc60c41cd841207da020ca4b0b2e24b40e68a2a805b00b40204ac58fe21ae460643a794960e9c56286c8984715f414848878b26221a380c70109e1213642682908bdb09e452d44fb8bda13ea60cc51113d2119a5d1cc2318312d4e6118ba316a5286e6158a1a863730ac18d475798521d5a156cba318460ab23d5cc290f55146e614851a82f32e8c0bc43159746308c18a45f59746308c2fa45219746308c29045d79746175a4f7cba3184627ba1a1cba318460d0a19bcba3066d0a965d182a48a9f308c2a744f998462e8c27c476598461d92005cc230016320464a44af985612ba27dcc2b09f531966148d9098c7308c63f4c61984631f262dcc291b253166288865c98af06fc0ce45178d6a266450c893b0fce145a2a2c5450cb531561e78934808301043564c51884e0fba468c74911a100ae019802a989f04d43604c4d80662fca503c92d140d0d56510860f0ee50cf66118c2917460cf43ab8c2d06a9312641d8a28902f250440b4c478a9a325a622ccb7190617c258cc9991492135c58c4c438b2e07344204c418b2e26ac37246358c6a0c5a61cc03b187130fe26b8986987b2a9c1914c39826a30de26a8196826f04dc5ee4c35933224ec4c34c3381ba02a41474837871e20da101c0a50405050e52487f10b5504b60a1812d0d8130c652484d5064530be09f8bdc985b35845578d62985739844d78e629853362c1c68d8c8c6732943194c278d3e26bc24048ef8c0623bc28e4575949215d40da8ae70dd530961238243051d052609a8148984731cc0f28c74984310241f8436d9aee0db46bc4b79824a292c2ca8b78951311bc544846a983f0174147432780720dac19348e18a7219da3ffcdc511c11fe65958e108eff1fe43ff828c800f1dfc003485f82f6217a60dc4bf1835307631b853a983708cc147808b040530665d181cb020e2d4a556c27f04d919f61fb8aad07e919ee5f08bdf0cfa19ec52e4c17884e0fda60acba3148e2f3451e8336965b0a34596872e96f32de449a4c138b8e21cc20083f691b32e8c5238bcb0cda0cda190cba306422362608ca031add1fb643887ec91c32dec470496f898a25ba607c40507e923763f787f5051908f61c7823d06cd0c8619082a50cda2f32229c431084e114c46e8a4e85b700bc16d4c0d8b2a3012605c28f058a0ff2604ca4501fa2fc2603c05f17e130163068886870335dc1c08d7898070c5c65a8cc895b32b643424c0183b609c2577c13f0b7e01640ce8b37014a15c4577828e876f04d42334079875e01e41db414d829a04aa18bccd5062d14ee66a853a86633354198479d99aa1e72172ccd505c90cf666a833c862b335418a435599aa0d525ffc50d027e119455a846695b32b6433b4a2d93ba28b25fec60511fe23ca5fdc27b026a2fe641f857108a92fde35a87950dc9)))) (q (q (ReplayFast.packedGroup 6 0x15de09f857690a71f9456e4133826608f410044f79492266427b485188320afa171c85310a20b8a6b3ca45082a2c1a37fc6ff0d1d2ca659483b09acb023c5948d64994b322c65289b69acb023c03a83b09abf04643f8851c9abb10c449183f49ab7291c13d804d00d534be26b819c99c3140c69744f9864217bc6298c67191a13e467082ac9ab310145ad4d53948e109c5f54d518f222452434c1731011148629088689993291c04d8cc89a9f01fc69c4d1f887215c44b744179a96347a207c40f082d35365288449142e1972684ca4f12463422328c42f0ca203ba5bec7790a1a022c5be4d49827e065a60fc7110d092c0608f8b01183d157647f88730ab9351e0f184069a8b079420342bf89a60afa623c52d0a66296a622c27f128209b20f8c1f104d10a8631382a08c6b0c1c477454f83b60da2156c3210bde314c63385d30a9e31146418521055a311c31a4d438996297a6a0c4c514bd169e00c801b003a169a69fcae90229214e481885305c534f62b882d7090534ee09e848b08d10d062608529068134e609f81fa939710bc1ef437d86fa272a69bc13d048607e21abc35b01720d5a69ac3e111a11f6e04287da99e71e446794a2f92461172151c50b05450d9628d87ac847b0d941b5823c86c70b5c1b2836288bb28bc22e4b3585ae11ea466c23306ea2f221b9c16d103a06ea122c277119908f6122823c854f322459a8373054e195c60e4d33817e07e25c1ca510e222e0a698c1810a6a12ea5c2ca510e0e2e125b8cb7114a1028e05181f89a5f09140fc4b318862109c59842a185422972122c24504820a3a070c0e101ca1aaa56dc14503751cf639d8adb0e7906c64b481b08133291c07d80989a5b05142458480996b32d41984bd38eb22f4c6124d2b90762612667ca19128a251c58d4bbd9406333a34cc6990d262ef2694c76f0ee22612693c5e50e7d30565228bb718292c4e13481e51625349600d8019003a27324ebcd830f5514ee5da8a45148e2f2c4eb866d0a751d8e3f387628a77307431f853a83db11cc0f685f89a4314ec2fa8d209a4718bc6a64d218c7e307268dc4c51a352f665ec89849297252c3534d1f949635843178c289a3b1f9c4854d1b827e067268cc9751a2f2adc27743ff87fe10841fa4d15915a242a689cbd5053215b2688c3ff11ad2b0e262813f1585343e52489090af6133a686c28904d9342e65f828c8b8b29243f385c49a13179435046f187c21bc2683c6b514322a143bc8ae119e9203e01d8171101d34165258d630c82331a490c92114021e6c343498f931e137435c82dc985724dc1344b43926e09a208dc11b16852f3e5238bcd021511c6262813f0a1a11c245ac03503290d062848c2a85c30d0417046e78fe228844c4458f949622d42c786e68aa31a8457185508d5f1e3c37e889c8b5f291c2cb892d0d5e229c2d786108937126c5f048698c7e18d2357c7950d5e21a43088bce977f16545df4d039162242a0e6c1cd0e81055e0aa81569a0337041bb4cff84fa300267ec1770a4533ee5aa8d6e99a3370c1bb4be999a215b244ec69b0e922272485ca4b079e239c2c78934909f21a44854743959a1d0a2afc2030329042e64b8c83189630ec5da83210ba6042c52241dd97c2157c5ef417382e60772085c84f0be2042a59acd631496355c6268d6b1a96190464446e7836e1b9a1a9c14100b10cd619a8352913b1d0c566889c95232cd463646ef97c219e45ef46ed8dda1bbc52e493d95c62a422a3c2f316b5042e60e8547156e2fa45f08bdf0ba2042c00286568f7324f43dc4cf982d2335a67bc2a50ba5333e6b78ccd9b062eea634c03b0812031a631ca470cf223442c68492972f1bf45cb4c61948e165c3cc8b8e98b7352c6264c459906322c2f58c448f6b1f243da4c4d8be63224632862f1ac61cda29dcc830a423074623853a847b08f411d83669153181c4544be99876307429d897509df13bc62e4a3393fa28ca360cc5d0d82317a5b7c12702462dba278c12f024613c2443c015001a2fa23cec7e90c02221a253c43d03c2129a180c011001e0c021a3c79d068d0b9617283468f431e743d044af85ca1e821a0c4af06810cd625783348f57316c3d54c0598b636925ddcc5b1b450b3e1678c628663333c1984b6d98d23182520cb6d149517162e28a4890c72e245204691978a1a423dcc8630f710c9e1938a4891df183c4774a07940e292a5bcc12316f12e5629a8bba96132e5452342c9825e0b2218cc021003a0c623e1c1270f85282621c816d098a28a249fc1db16111c0637f893e8b83170438045758fe630120d7c1af0ae921b621d8a088f6b21b43da4c33811e30ca015c17500551ffe6da87fe96370c7c46e898881e7291c57980f28b0f291c07e8b1a8af3161c2bc462580fe189208acbe117be333408a4b1d8bca2c7237ac8570de91bee16986fa93df0bf462645838106160a42ac16910a905ae0b5816704f514ee4f7853a989b05ac62644998932386267ac78f19e71bf43b945a3996a18d218bcdab1b61055e52381570b450ab6156831699e31bac57386a899df10141d088bc867b248c19e4ced83b62ab2675c54f0bd533a6179859e8abb285c3f889230ab9339e2c584928bc3234439e44f38bc213ca632cd8118c90c6e595831a99cb0c2c32f4ce382e230e2606c6b51819338631f8cb499bf) (q (ReplayFast.packedGroup 6 0xfc52445d5827606f40ce4043808609ea2dec5bd0baa1962514c16d14512a865f28aa11a752efe3888c0c974b056c0ac8a3d0dde291a44ac28d0b222252193cd65064d2e461678c3b05a11ba63748a4485a70b4c52545218a420ab2455c711172113e64558a4688b7116c5244343868613e228cc3430a310a9e1538a4a867b218419e4a3390e628ca502c707140916a648f85a894c72f2452346b38d662efa454cc6914890bc6528868915e21972158c2f10561209e43f8a628e871d0c3a04651851219423aec309104d18963ae8bd283bf077c312478193ce1e02433c867115110b6207842c896f12dc6de48239492100441146c38d86292a5d0c01d0032072a5cbc023003e072a18dce0106352e2e01e80c68c4f23cc47a862688ef20740ce446d88da11dc0ce4b6586060c244a0830312860c2c0a64afd9276235256bc30b00b117f609f84d50bf92af662d8a4886ef0ddc6e08dc30c7a366c3af4a978a220eba546cc1f14a128b614d8654931b278c51648cb89da263214ec8cb12360a72502ca1915ad27ce0a086950401016e02d819e8aef143415e857691b70b741498b6491af0b3423748ab884e356a241c483151a11fa3ebc53519f91e5e3cb88ea8eb7044c62a42ed82720bb23a9c8490b61199620183fb11ad16a6218867c8b170b142374527827e143454b8c2e89eb08d46c5447188720a3c2b882c508e112de6df8b4911b512c61e081ca864f0c9c5ce44ab948e164430a85a888f314d4472447780b227ca1adc36706b5116e1608afd01b22a6a116c2c71035035e06b80ce81ff021c2b88a888137389c29a88731c4e026c52485c7072103b615c83ae8137389c07f80ed045a21e443b831f1c4e171c4398a810a6a266407f809b115e22ac28b8a4b161a10cc45e8a45148e11dc584840f17222b442c586650c621a6427a422d9c4e05dc439853501fe03b404d88af115621e457885c710ee09a4135852305121cfc1ef869d051a23741168289133224ec713843316de292c3a9875b135623ac5fa852716f108b65238ad11c4e21cc29a85c7148a1014472830f148503fe29a8177173d03b607f80ed148a026c457887915e2389c116845314962e54630422d9c4e05dc29a822d05121e3c135422d87be25a471384c50d3a237421c853d08a6292c4e387c705220a642868c0a81ff389c0bb8e27098a04fc02c40ed9c4e026c45788ab10e6219443c8af10b8e21dc20284b70cfa318c71384c503ea0c1c25584b1096a292c3e380ed1c4e12c4262853d096a2144255842108562af45c5822d1c4e12d4428830702321014262848901fe11e409a845b08b22e9223cc31f1496016414782990fae2efc4e38ba0845b11fc241869f045a1e3c53540ed957a291c5cf8851080a389c6288a0514320c7c3c88b9718aa044c07684790d3e045c3a24c638a6a0fc208bc74918c5044e0898117022215c262acbf118a928162028b050a460a2439f896911a2318c0018a0518ab1f5c2b84c5188fe120c34f822d14d62c741448b04974b35a44044ba18d220a4255ec13f011a143422a8059157a2a0a5c5cb051716252434f847e96c3291420283d1011a14344e88a8317ca022460540db87a224dc06d82728433084c10c86a2886714d42194ac9948e109c028806a957b30cc0fc469990f221dc34c8460939310e446b84548a5314a439344b79c4e12dc56488e48dd310140408d6901960ecc176c089157907f607d87d6813721cc43c85c710ee389c6bf847308c20b745d082b30d1e026c17681fd15022922176c4531c4d07f6144869d10ee21e41598a4b0fce26ac5b082ed148e07f413f8d1507bd114e21c8535060e3502219c30718a1107652589ab18a9026e2e388731c4e14d404d8ba11afe118443c82dd10ee11cc159868f0d3a2a0428e8a4908622e9445185e50bba114c523841d149610cc13589ab0f1e1ba44e44ba58d3a389c29a841d04d61e3c1ef81db04e51ba60fe86e8883b05dc713409b9afe118434e82971c4e14d408c8307097220245038a470c9609ac217809b0f1e10721dacba5076a11fa6b4c40501020eba5d0ce2717420c1c6bf8461052e202408c887708e61a745038a470a6a192c511842f013635a268ac5dd1a292e86713853514110aae52483cf0fce2e841554d8b811607e215ac2b505a9362656086a29b0f014c3384d7f90e6389c29a85c71afe2a045248d8918a214742188d871495025604a86b69b13389c2e38873150229246c48a45060e292c25c830f0fea0a4c29a887910ee0acc5df893704d136264398e27060e292c2e38a81149214d42028b871b0f16544d5844e9b031a242e48511181535fe7138a471afe04641838a069aff389c52385c710e614d44728a4515022b445244d7d857a11a2547c13f14a62a3c0ca4c17880a305a362c6c514a135ee4cc803b149135e655d827a9aef294450e88730d8b2e0c57b8a9c8d1727ac34542b185b20ac210ec21d049a1b123dfcdb70f7e19243e8829f05c213ec1c18e1f1c222cac5bd83171b8d35d628886889acb076c25f48d5933216aa467c8cf11aa2972531c71514c534f669e828e87fb0a3c16183fc8a3313e463643619b861462169c36106b6011c026828f05a609ea5e4c28b01310dbe1b78bc880eb01d46b24d73948a06f440e83c91adb021c0654d698f1e0f7a56ec0810195) (ReplayFast.packedGroup 6 0x283e4d58b7693e7050453e89f28f0f1e1c3b946a58efa283c35246898e221a2234cc7750d311fce3f98a3e968f01240e081ba81430284052819c8d932864528418f831e1b22517ca470f2217945174b2d852223442ee874496131e442f28968925318f44944af3943230d2558c2b906550c9e2008c99064d29966de83bd1b7d02de41d84a1187d01d65a7808b00ea02da4e4c8dd15f920e63fe88388cd7291c335891b0cb5123e2478a4685db0bb452848cf919e36fa4acc13f00b1253e09f8c36915327844fa8b5e8b1313542c4440b9212102a44cc4c309c104c60988a648fef1afc3ce47bf928e0b7423088988f13144417847719492105401d8818878714041e183ac8ecf393c3df472d985e143409f808b00b20dca37dc71116390ade15b86fa80b72ec41af806100b51b9659b846c8d331e241754665948e10c45a38b088cbf201416f411b948e1e5430c811a8c6b0a3453486b28c2b0a3c40e80350331181e1438af28b77367c5f48c888b5f291400c801d006a2c045f845658a7a0dcc2a8c02117a5133e523859703ad11ae49b826888670a4c49b43fb948e165c49687990bca124a1fac71116950e9614687c916590e8e0ba8522873304d421e846a85db24ec2dd42cb8aa2293a10ec655000612da0e4c9270fca2ff207fc2890f1e09aa04ac2cb012a18543058a47148a10140e48a4f14a227f404a860b0c3a2944527876b0ee224ec07f41c9898a10e429e831917a5058629a865f0aca07ac404883481ff29142028a5105e22f042d682ed08f102565288a4f0ed61d9c3b7877101fe27f41cc8535012a1b1434c81c90b8e11843fb8a81052e1a74178868f149217e439c894f12aa2564523842f0bba22bc45184330c96292c40483cf11ca0fc43968a45081e133a04aca4f14a227f4165876b0ee2131421c853d02c2087408b80ff149e114c525816118c2180c3b3876b0ede14d44d589b514a227f43b88299074a0b1c52487e712160f3c2188313126a014c0358257050e09e41fa84c508060fec1d18ab1139204d404a43f5970e2b845e043a58532045c07f8a4f08a6292c0b08c610c061d9c3b5876f0a6a26ac4da8439098a0fd420183fb08022ac452487e712160f3c2188313126a014c0358257050e09e44a489c908de04d41d2809487eb0a640b08767022e1dac527876f01fe0e6429a8453149626ac4da8a510ee20fd42e38a8107e22e1c524811912150fd65288ae1153908766058ae116e9025604a880882c3045c2298a4b135610e4262853d149e294407f82cb0ed61d9c3b78a45080a05845e982c509122a220b0ca4b13fa291c2d78597125a179400087c910ee1b9445f873f1846058410e88d08733293c52889fd0ed6186c16e8be681ff03fc30c8b95148d03fe31a84c50872181c522840508a6292c5288a4f0596045c3b5876f0ee219943038a51115224ec1c4838b148a10141658bf501fe1f3c52840ff948e0fd41cc80fe9153181c522853514a205dc23c830f0622250432f87cf148d1996178851113d6158c1b980210532021c4d58bd31152291c524892d17ae347231ac607148a023429346078c062e545234471928233921ccc2c507322f4a1faca4514ae032c07d8bfa85970b2c5228035080a15a2165c1770c06291c1658353862200b2165c353059615dc262817704f604d402c42cb898a0b2c29a8635149626ac303860b0ede1dc423843538a1a293c3078603148e181c305876b0ede1dc40bb84c506a610e41c580150a6a05dc662893712de173c66180e3050e0fd2314c42f14d516ee4f582f08b4b22c447343f58cca0fd21a9ca510fee1b1423083530d1d11c62d28aca822f293c08b8471087213142dd8771149e045c36245bb8a7a1dc4527811703ee0dcc0108a51153a1f3c5708a4708822912238c77114a22a743e78ae11812291a220c40517a50dce29e858a83ef14445c14117822e293c29a8a0902ee0c3c188838d08e2330c29a8a0906220c3c00f8019149e07dc0bb8d410ed61d9c3b882570506294452387cf0bf2180c5ba869f0dd2110208bca4f0a6a282408c84c502ee10e46a0876b0ece1dc46ad86190c06179452282fb060e0c3c188838d080a22845248a4b08e2308c2d48c0d0e7e1d3c0b2811704ae294422087cf010227446c04117949617944b482a90e7e303421c84e306e616ec02980eb0f8e18a408b8c549ab7291c1418535141205dc1878311198511c65788a5086e7138c6068373003a008c2384cd785ba29420fbc1f7149e219452841f7949e13140bb8535141210e43b88a5117062a740fb87cf0162291c66b8311126d34c6188887495bf0bec69842ed8a2227ac0468adf0886032c4e882ed075d16ee52585bb09a1350629a88549a2b0c441d04cfd88420fec33e4c71879e2f22220c27b0882313a611ca451486269a267cc23099d31a628886889267292c42489329073288441c4c63858a0f041d64c5b861609a22a5ca47051217942a54c5183ca1a1249ec93704e11efe6cf87be82bf17940af48c7949e177446389fd10ca24f45b345c994a224ec2e44c1f93fa307a3dcc7fb0f71307e432893b18e1162e14785710b15303634f814f0e710c762bf831d0dd5031606280dd08c9214e493885285170a2c02881ba97eb131429e4bd3948a0f246b6828e8597292417d82ca979329246c486f2807f))) (q (q (ReplayFast.packedGroup 6 0xe341c583a103ee20fc1db4d3d811213a2696cd2d1a7936a62fa85a2946727ac5194ceb99f629c23f1cd550fc52d166408cea95570a6c1c0492b8ba234823f1cb951555103e207827a8d0f1f8c5a244b390e62ea2250c92b0d0d03c641d86bb0966261202ac83b0942135c2db4029805201540cf8195098a26ac35d843680ab015402e80f0886f135426b8437149100a6014805701e1369e13d885f14a9347626b84c50b5515fe2b8857e8e7b31b439e49db9a3a276a538cccd14e22eea2a6c54d180536966418d709b470b1c1974c0b97ca302a6cec6bd130d36666b68c8319492e466aa8b90845308a411780ee9b2f05b42b54d95859a11ba6c9c809141136462ee8b3a975323fc53f45f39aae17ca054ca47124618643c88ba8814702a40514bd58be2216408384ee952709c4549826c86c713ac028842706c50b5613d83a105a92d163db87e0909b294423086c48adb15b44268a490c82292a1c0cbd507022d126c7ca5110ee2a726c5c9d706ba1eaa0a3c48b028d361661d8320828f051c23d4c6d989631b2555cccd17760d766168d6a86b30d7455583588b0f291c21385869b0722346cd4b6d9942304239ecc3b0bd11b5639f86d50e792a5616e8a848aff10e4544403f8afe00fa190c32118ce2db454a85d287fb158c1fe4d7199d6300c5a9854d192133c6202881a996f273c6334917922e23d44794c9982d233fa5dcc50d17710936125824d0d450dbe1b78379046523366508ce486df0dbc4664c659496247c6324c91992e2162647c78f0e71323664f8cb4854b0a946338b6d152a33da636cd7f18a62db461d8cf698a330ec2f449b78eca26da602c89513221db46b68d8a82f335fc0bc4bbb9b0a2eea5cecd8518091eae6c287aa96ab360c60247a596aa1e925cacb551ae1280e50187a49723280c6b84331996e0cc25a9ccb718d92ca65c88c8e945f2e44648400b9722002a167c2cf191d26461678c90912b0b3c00545eb96a617aa2f8cb530be117a65a98c8c86430c842f445ef864217ba152c2a50bd10ec659483b08eff28bc527461582d21852133c26714a10536185814c835b251c4c841a9835a06a21d2c77f07491486308889486870d0c29049f38fe233c24efc9df14a11bd617986f490e314d45ca46958d2a27ca431c87110c52b6600f8b9c8b7b184c2de440b88162922437cc9914911996213866483fb07f4522480b90e62c322a5c2830a950a9e153832c8257059c09545458a8a291a340cad914a1096e340825a8a5321bc294470f8bbe1c3c40547e990763142359c7e90d6529fe3f28a7e936f1db44db4d8d99c61354487822d16d6293a6a0c7e715090b965c88cc11a8232441728ca10a9e35b26c5cca105c926de4db82e49b13285c3f889869b0326ac2d945fb907624ec2fd4bf385f616720bfc03102fe0bf45f94d7f854a17ba116c3a1045935be08b8cf49adb325c31f8b4e9ab703ec04380ce9a83002c648876c9a4f118454e4d1d90ca293a29fc42f0f1e14fa688c2fd1a2104ae0a5812a882f105c5244d11880a0be401d8396863738043d7864911f60c6a2c1c38b0b05106e522841b0195332652384271991073e20482fb07e5063e0c781ce9993291c0288cc899e304643f38c171495313e6788a48962b023458a45138d3e313a0f5c1f904861d02068c46d012f0344233407d80fa025c1c581eb0d6d0cce28983329a0b008400c8233010a076c3234099948e09fc04c4add827a08cc599478795ba291237ec6fd0eea1e1a0c7c18f0e55319652587e512152c3e6828b0f19112f760f288b296b702345ee4ab98b8e2942186c013001a0e8418647379912319461687368deb10245ad422d882a08b2076c41501d91bae15d84668b871e6434e85f88aab294443c86c48a531c542e1440f81022a0a1d9c0830aa90ec61d983b1081e0b34375450b8a16100c2944537948a023420a8ab889e713cc523414d9282053413d42758a6a09a2133c9fd08e61a12130c3350a6e0b8212dc26704c2096c13a87510de9167e183859e970b29444328b8499cb358c52587a50f5231ac501437186e20dba663c1691415331607e8035019d32e616686a6994724dc39a4c4587463112624c9fd1a4d27de0b684c51891108e0b4842293bf27dc4ef4bd1927616da51fc5351445201607d8bd089971ae44028a3e8187292401d84cb08120bec0614c6982ee148a4dbcca5194119d64db8ca30cea325a256c51118d212b44864cb3881e22f226fc27904e5136e26d84df14b516f643f85bc863b0b3418e40a1827202841004b9d803200845ce4a6d94da17c264ec7770efa2972251c11909ae128c2d549918d62285c4c84a2d945a12da467c8cf1b79120e16b8489090531560de813919651e9e20283f08f4b1e943d38c2d1add086e10d822101dd174e19085d2987f17944968662986f292c3f3890a91f3292c3f388e690c301e440e81988f47218447c41a983521e8a61acc5318cd308e554840907e104c621e813097af250c60b4bb181021ada5cac177173d09be0f2871104dd10362068d10916b074c45a4b0181922c1c5804b7794a22864546489993561ff44c44863923e1f24346415f85ea2262093c127148e1e64431892302bd2dd64d58c9c94d71e642f28a6a969f328c65c449599b2125246ac7f111a92d2e5258d610c5e331a53ec9550d1d) (ReplayFast.packedGroup 6 0xa7c70f83350bab0e0c256435186a21f4a2dec3511c25169659587d28b0f2cac709456f9b6e371a295cdb50f61142e6da8dc689f722543c1400b80161e0a271c7650f05132644a876c8983002c3b6429f9c9e0a7a256ce4f09f510de04986588833006c56e43f58a7212b21edc00f19290f560068cdc8787349c52841ff802620d203ac1ff169a01d2077c0ef14910dc63818a3286df131421b412786e20dba091c123024a049a0afc43902bd0b7e295841885ab05842f542178992142a0dfc863149d06ae38585bc833314e4478416799d60c920b0c3210bd101e603c807d1225045e17981be81231d7401a8d25080a059c1cb404b94a2286452783c3022e09f4527804b029e294450c8707080a21b4048875d029205344a083a100ee085c1da409182fa09941c588bc809702445248a4b1ba6293c025892d022e294450c8707017205843e789470d6a165c55f879713561dd43bd84dd0d86204422f82df13ea278442241619496374c5258a8514a102e60a484390a6a130400a8a288123012c0488a4f14a213643bc8a19115625146c74091822e012c16384d5007610140a78a5114321c1c527814902d206645808d67012217541cf8d110912335459c80b9035620ec3e787bf052605820d5ca510e0e293c17882d5122210ec5e08a9f135e06ac23d42d594a21c1c17884d50add08a626a89ef058e2a2410dc83b107e1e241c58d6882ff0e2c4af416195520b52025ca47022e05240b48161148e0e8443a804b07ce0f6c10d8cf882c305fc698816082ff045c52887071432293c4fe8b6b02fe292c6e98d07148e257c2028229080a206a114c169058a0af46b989b1029905fe52385871992298c2138051045234b441d843d17822f5a08bca4f022e29444fe87070bca1e4439f817f14a227f450c8707071a2f042718b830f9e1afc38e83f482ff1d3c58e869f16d6101450c817f117a09741328263076b21b4275840514a21d740b28b47025609ec0408bb1150601c414782c5076a0f5441d82f089c729444fe8a190e0e0e345e08b830f9e1c843df417f822e293c5288a4b049605fc5278a51022e292c4fe8707163a1f9c49687910db616920bfca4919c634443b84117949e2dac08b8a49148e05fc6d14117948e293c2028a5113fa1c1c08b842710da2fac2178453167606a43a783af827e0c6e5218b32822f36ac31f8c97179a35fc44a8783149e2dac6cd8e4f14a237345c28a4b0fce18bc08b853504ca273c61d8d25054a37644c88d6d11f6341c60a411794961f9c6d58a51143230ec08b8c150ef21ad46b78d06822f293c5b58a4702d22e146928dd9179a35fc61d82a5132219d44e78a5114960a2c31787e71ac218fc64b88950f0610146cd89fd14321c1c7278dcd19021c9c1a387a90a3636cc21c84e317ea1314698811715be375418d809b153a2e0c0fb8a2512ce279c4f0858b0aca1bf422f80871b5e36b41d748fb9c4e35842468e0119021c9c1a387a90a361eb43248a1b104223ea6ecca4b0fce271c5164db39c9e389c18d88211ba9368e253822c9a83393c713831b1baa0b1c26a8bfe991b1e443018c8c9a5b13ac6964a29898a20245144ccf811e2a0a228c2c508a1027604e816494f336cc53c4a75948e03ec0438a7500e22a0a499c08705960f1c5414705949624b43f389330b160dcc14d84d7168223e43828cce8b4b24cc2d24c67981215920bcc17918cd33ce1628232837f00ec0df4b9d987634825c2cdbb149d0d3628d87ae865f0d341a283f6837f13542ea81bf065d23ae26a8da291cf184467947939492352c5ce44839266239a227ca4b125a113a1e1ca5113fa2e12197c415058e0cbc1b1c38f06ce021c1e1424b925a180c26c87070ef235444fe85e50f2222ac4588c8d10ee25143e487fb052222fc125872e829307a421e814885171e4c47541a989d605a45238051084e3764664814f16ca0a2c0d4836306ae29242418d409bb3291c52782831592354c21784eb0e0e05a44fe86d50e9e05946ec8707149e27f450c87790d6a37446478ae10db6194a6ecca4905e60d8c1478b470d3e323a241c83b0905337e1798cde991b16343338c3e8e4f325c31f8c8c8a0f17c42d144c18a6a282418888168833130428384190e4d11a6166846891f72cac6ea88fa9baf1dec52e4dd59a9629245258d610c5e2ef265bc833076d2e766aa8b4a8c6f325c31b44779aaa0d72228c451089611da1aecb5506ba2e72220c021003e00642208a448d072f843418bde86db325c37c8c8906da34840ac8cb69b831ad44d58af489cb1ad427242bb85f20aea192cd61149633ec6e042bb8076135415d83249ba704643f387708087250c0214dd18d6a33d26e7cc9f0bd230c46404b0f9aae35ac5874cad9b9230a234cc7070d3132ae65687591955372e0118021070137260a981550ad937160ad815d0ad9370e00c801b070137066668d230fc536ee52887071b7532de0838be897a328645e845a596121692618cb9702292a9e524803b082a0b1c3b88aa7186115162178544996723fc65947378e6e367a629cc53196d36ee50c82ec8a0314042324db98c7e32d26d9c0dd08dd0196523842700ca250a579c7e715e536be16682c7179124166448b9c908b118433040ef920a2114326406580ca03ba495c60f143a12ca1b6ca4b19121be41b6892a9b5b)) (q (ReplayFast.packedGroup 6 0xcec52487e70d0221e443b82fe86771014528870300760bcc52782ed13fa135416388eb04360cec31d8c13196d06760748a51009605a429c8a1704d21d740f08cee81d303a45b58a4e823b0b444c882a50a162f2a074ca4b01d2012c0b48a4f14a2285c43983e70ee215144a38945107627f438182ed033614b429983eb094e02346788a83057a142c523855d1a1228e45b083d1107a0f1428a84cd023903a652583e7033a12d46e98a51149e27f4074883b0d0221e443b82fe81d32944381819d149e0bb47008dab1b36292c1f387710c5e358431f8c9718760b4427d804b198220846a584af0f52146c25a8e271ba605a4692848d080a3734706850f0dbe26446b68ca11baa14ac32487d1053e04fc28682e1095a0e0c70f87f916f624046de8dbf169212dc1c983c1077a0f14236816507ee239426684d3047603a452d450f94a2293c4fe8a4b096a1a0443c887705fd06761f387711496374c202804b14a21c0c0b4853914c2155c42888e50a3a28dc5278a4705120a142e3838b086220d44fe85e50a1e24542ec82a908ba22cc41f8297187206743e484830b6a14444f5816312c61d6c3d8450b82d20a0c43a893c8337012c0cd8556896b14d450443e787ce2dac52743e7949e158425a81191496294428583e7107627f4340887910ee0bfa1f3ca4f0ae6366c0258cc118760b445288a490c521b7c4c88d6d1942375408c850b0ac2185470083ed1b9a0f9c525862f1ac2352c31f8c9709f612bc3d4851b02d2349424684b51c4e38346d5852b0c921f4414f813f0a1a33c41708091059a12b41c18e1f0ff22dec4808b49145a15c440e884913762ecc35146df98760a941908bcd0cbb2edc315c4d915a20b72314ca4f0232142c2b084b5149629444fe868110f221dc17f461594a21c0c1768a4e8bd729444fe84610d0115ce17e8da28ac315845b58a4e8ac3012c2ab8a4b0ac2066c52745619b36012c6608a61179635fc61d82a5132235b46508c050aae0a24523850b023237346c68a491baa1e0c6cd851b14a21c0c5278dab13fa179448a85d90e7e120c3a78165043a24042b0419b809629845238a510e0605a44fe85e50a8a28c40cd8b93128a251c3908a3b0f7d15863d68a510e060bb4700833f13fa35045bd89730ac2026c34045619c1a380424685ea8a17012c52885390aae0a245308a470232292c3818a4f13fa22c448a8561009614e42854561949226ac241ca4b125a120a199c4250a660cca2a8ce270bd1151652889fd07c5145649e893704f60a2414185450e69142e4f8840687c70f8c52844598c121e8a22bc60d0f4500264fc8008876b35846d583b5149d112e5878792887b0ff436d86df0c52354a001c65500060e4e6de8b49072615ca1fec6db14d50f8e50b88730d010ed66aa83251ad614ac28586491b3e1f44644829f1b8637241708a2d0f2d0cf651c833c86c72da452842e9895a0b82127c2e90521092e7138382842b1e343cf8a5c83fb0b444c88d6d1942333460888a71ac5067669a8b92833724b430b85930a9505be5aa835d0c5e2d5a0b5c3bb077e296a0a7c2c7082a0d8a0a4ccad0ebd012e5278b6b009503c64d58c36817313541fe4091858a29e2025c04b149e05ac30c80b9107610e455a843d0876294451088730e0e197434081a913ce26bc0a781fd09d62a9c23d87f10aba245c16b84050eba066c048828f103a086c09d844b033a05bc0788699029236220fec04b017210e4525883b107105261278456817302e4553816b0096293c5108a510e0e1574202886d0eba092c0a7809102d209f40a4814d128207f41d080810d6e0ed410a8d2c83370e840cd424b809628840b58a4f14a221cc30c81a88173092c05c816b0096294450e8a4f10e618640d4424b8096293c0b58a4b14a20f8c495824b14921dc415d82fd07da205a1f1c3e30032006c00e89d287c7293c0b5804b0c32294450e88730352292c3fe84050e0e2e140a481fd0ae20f8c28885150ac207d450343e39496293c1b984d5149226ac38241fd810e066c52b83a083531c1c4fe87910bca2a745c1873f128a251c390871d11ce1afc3df419b810e34f4065416b8096293c0b5883b14a228644398a9c82d7066c523816b084e291c07e84fe82d705ac229819a82d7066c52881a9080a066c52887070096293c4398a1d148e2e141148d2d135e20cc0b581fc8453007c2a841fd80a213ac2c5802305061ffa0b5c565150e06440fe862b0ae202046be816a833729445c28a4b033613145fa88630032007430a419b8096293c5258a51080a1c1c50e8a47170a0f8c00e8035108a24ac0b48a490ee20b1c26a819b04520fa422c886087c7012c5278a51148e292c2028b8507c6206a431c04b148e28745278873170a10141f184c5149e07dc2b2484581fa2fc21f1c04b149e1c1c50e8a47170a24ac524877107c60fa41148a750ae1206e50e887303ee159426b86b511311ffe40e8adb051d1f563a188b10916309a3e9c83b15391ec66ca86a28e4f36ac28546758fa21c9a274c29f0ce905e64e78178878f021c1e384e88bd31f542f4476592021d923cbc7ff09590cd625683348f07358452587a91a46280a3bdcbb702c11dd61f082908edb1f24287450b8a5636c4324850b0ecb1f445bd8727853e1fe433ac2e11c3e175232cc64916f617ae3e887f90bd3) (ReplayFast.packedGroup 6 0x292c52487e7133226ac26e86bb0ec614e413481e501fe052c56081528297292c52489ab0ec614e43f3899909ba1aec07f826903ca292452589ab0fce266426e86b90d62293c07086870296292c52487e71332238c4e38a4e82a729243f389991356137435c86b1149e038434382ab02970acc34d8b2e81c3056c0a98a4f13fa11842ee81d915c611d204dc535149626ac524809b0fca009452288ff098a04fc0bb8197007e052c13481e501c226ac49d8a17159506b62e885f0829725344a540e1949226640d686b909ee256c6a6409b9492292c3f38245148a131409f8177032e00fc6258bb51876174c68d8d9b0bde320c1678d85194a33046508dd5136e1e0c28d8025191603a43c98d9f01360094524814b1495026e7068a4b0a6a26ac6e681770a1a221c2468a4910e209a40f080ff1012293428e899908620e1c52780e111c627f404d42458a6a05dc291414b9276260c35886b9149e1a1c23082668137026c0ec414588421672070ca4f1b5619542958db112022bac070402594a200942868830804b291401281450e32292452586b30e2e29a454a81e5087213140bb872c828b14344188144829314ac6d886490ade2dec2d2829f05c212b41c18e1f0b0e380c5758361029228b20a2cd9b176a17bc64182cf1b0a33044db8ca519421e0c28d80251916312c5228a491a96091461d85d304c214e40a580e90e2a1c4c5278a4b0fce26ac4c784d71c4e05145ff8dcd059a2b1416e83a484c314345258a49110e1f9c4d5802503ca332c13482bd0d7612945ff41459c0238342468144848b14d401281e50bed086e2a680e8804b0094286883083770e2c1d940258376009410d417382e615dc09f850d0b06217c13d835309ea347a10dc439098a076c0bb872c83fb14340ed81c9910e332a0deccd90cad06ee0128026833b178c59d40279492143421c84c5063215dc09f8177032e1cb423689370532022c01381f9048e14d407f8a4f14961f9c4d589c706261d0c34d88f8804b00940a58a50804b29445258a490fce26ac2868a45027e221c0ce86b50d661e3c50c8a851a5626241b78bd9152a2b844dd8563057a1dcc56b830b1a92162c3968209007e0a640458b7d15da095c49b83cf186601bc012831d0762147c31c85c70e1d06766258bb51496292461d85d3091a38347138d9b0c5e35846a585ef19060b3c2648d85194a1e843d4851b1c02322c6608ca101d237543c98d9f033a12347068e010a72285c6e68116833b366c6418bb51b0a322c5258a49189630ec2e980e91a9635842f782cf194a3284713862f09921e843d4851b148a04ac0a28dcd158a0b7430484b3149d052e0ed8a4b14921f9c4d58d9b0c5e35846a58bb50bde320c16784c91b0a32943d087a90a3614346458c4b148a30ec09f8d65110e31fc2e98b3702961ad450c8d2b06de2f6415e82c50339052e6608ca1149629240ed87e71356052c29c852319961aec25282bd17fd052e2468e0d1982292c524813f0fce26ac7138d4b0a1a38040a5819b1076251c56a8ba11ae205146e683e5158a11240e48028833b0c2c236419b827e194c5a086bb17fe0164679414b827e076c286852319961aec15e8bd8828b366c1da412b9356194c35886b9149e27f42a9411d88922a6452741179b5614ac6d8856f0cb103a664b8c9f180634646b840e196f60dec1a88ba3053e387c2ea8260809729444fe804a812329444fe8bec80bf38341948674809721943304049809601240b48cfe809301245b58a4e8093012404380e9149e1d7443680710bca29444fe8703009605a449e805f0e9e2e4a038ca4705062b2202fc13f0a1a24dc102404994a21c0c0748a4f13fa0674176809100e220ec08b816900920b5c4e6404994a21c0c4fe809100be0124286858a80bf21b43ae840509d605a4528835901c2070401a837506f2017c067808104f6052c09a847f037615ac24384d3048903862b8828f0b1611fc06c88330296171c207409189d6006c01181650e9e02440288a470bca2cea048c1690ffe237c59d407181d22944381819d149e2a9c4fe8681178221e443b84530122021c54180711aa60ff465440918a8a2944074819d13fa1a04405852d0eba10143818bc105da1e2427581691a4a0474095858b012234b41b981bd0276051407084cd09460fdc20f834b048a1ffa095cd25023a02742c5411d88a2086a08bca4f022e04ac08e411794a227f40ce8703023a21cc41985451076247c51882ed01d21ff40b4819b0a5a14cc1f583e50122349408b81fd154e13ac14d81bd0276122c04e811f1a5e159c0fa834f007a1a8c4978a5883fb0a3c49985e514e904ae1f6819a823b03a402584531c4e1234436819d0eba0cec6a58a49080a37345578d9b09d6383452887030c7e325c0b48cc1149e36ac17689fd1c020ef461d8d2505a2047427d8d6d095e3284501851b072620ec4a289470dbe04ac2e3832f182e02745238bcb096e17943d68b3b0c921d243e88115053e0b8425683831c3e1fe45bd89010fc607f454885b50ef504ae0b48a5113fa1d74381883307820e840f0812a87831014275832f182e024404e8a47139a179449943bd94a21c0c0ce8a4f05da03a4436875d09d605a41a283931076349404e813f094e24dc4a183a116662ec4037850d15a90e4e528819d149e27f407484530eba))))) (q (q (q (ReplayFast.packedGroup 6 0x1b92085cd551ac635ac1ba4047808e114c012404794a22ed42f78c83059e361465284c91916083c64b8c9f008e09141988347148a293c6308ce5077a366c28d8a4707261574012850d07562b442308dcd1ac62f2c24689fd1c4e38041a888871a9630440858a470bca1e644fe81e503c224544a1851d086219c40ec86f0821730bc04984f105ba2ddc6608b530216042437c8d9f1c1a045a1dec025176a17bc64182cf1b0a32942648c8b041e325c64f8047048a0cc41a38a45149e31846728a4707262b441d58461196227f45bb8cc116a6358c67d83431c1a18f42ae8dcd179612347138e010216355c37c835d0f5e19646d5890087571c4c2e1439394920d420d9c7e710ce1acc54a4047949e011c1078a45004a06cc286888706a2285c3f8842711fe04fc43989fd10da0c2c5cf80ff14621a1441d838504a209245cc82930612013434b82dd005a182423185e3086e25a40fc8a59048e26741b942498fe223fc4398a170c1e2efc1a7824911e50e1641d830b13fa1d0c39f869f0bc60f6c4e182dc8207312c08142498eee1df41e641b394920d42084cccd14e2372c6e186571805011e0128427041e293c4fe813f0a1a1474443886d070e0c244a1830b0e221e3c49b883f036604c413984df171a2cdc396869f070a0a1c56a84cd09a61d0c37d8047049203d40848a5a870f143428e888710da0c2449b8cca841f0094436850d03b6221c2df830b041e09ca122cbb5048a291201cc03911d505ce3d78aeb0c9205ca1bacc83176a291464482a71b8a29b42e881071555050e26a84d702850c9e0ed8a490a1a0c9a1b0c1e3126e20fc375435397c22f7c083867f17d10d462868830869f1ad44ca89a30dcd03a66418d851916312c61d85d301d1042e61d8c97021604721a1c9d71b16190453743158a522b3a081cc291b96370c6e28c770cae0c545f08bdf020e040c5f4410d99062f3464b8c4b176a30ec2e9834f148e36146458c9f148a168c08689750d060d82012c02514a104366418c3b18962ed42e9810d1b0a322c64f85a3156e0d0a1a7cc3b0219054e6418bb51b0a322c64b8c9f1896054c522432f99062ed46c28c8b193e17bc1678ca5148a32d4198810f14d909866e58dc518ed09165238bcb0cda29b211bc02514a1009e2258d9e804b009c0128261148a009c0128245046d098650c8711183e293a122ca4b128e251441d8a4f10ce18d452485fc846f009c0128a19149e219454e41fd97fe0eac61741f3948e0a442ed8b5d092d04761a9811c83ab14d40c2826a82e7380c197415381d2175c601810f8d061252013c02514962914013810f02a6293c50b87fd123e1ee45ba84590565054e0b9810f004a292c0a98a4f0a7221941a841539496009c087893b004a26ac5228261149216cc48486bb04d6148c134828903ca054a0b9ca4b148a3184527416f88e622ca087c50d148a292c0b78025106229240878a4e82df38345258a4503e605cc01385390a1a292c4d58025148a05bc4188a4915a214a40ea8a4e83e7318452741d58f6a32ba0b7c1730a6614b46e6848d004e14e42868e011496389c5da85ef19060b3c6c28cc1136e32946508783004a35846458c4b179a30ec41885d31492352c3178c1113ae07543c98a4f02de18f43d786490fa20a7c17084ad0706387c3fc8b7b1b5624020eaccc1190635c4074821b18ba317c11b81d5093505ce0128a45149605cc28688311492043c52741739c1a373452580270a1a20c452487e7091a38044d58e27198200940b98c7f0a46149c0fe86bb094a0eac21d81f282e72ed42f78c83059e36146528ca11ac2352c60889b70f06292c524862f13ae312c61d85d3135600946458a4501d21e4c527816f0f6a045c6d08417179e2b442948d0a823b312c1ba4027949e009c5228c611495009e5278a4b004e05cc08e8245004d05ce2868830804f14d4013410f889a219450b87b5158a026e16e8266804f293c0128a4b148a009c524868713d21f0443289991166343c239402782e617dc0f28026804b2944012834f0136292c50c8dc10ff6200425486b517a224ec527895705e104365da8a45070e216202fcbe117be0cec086810f12022dec02f434f81360d3c0128d77149d0d0e6418bb51b0a322c64f8a45068605640ad897507250d0e6418d851916327c62585d309de2f541a143938ba2141a1a1c343092a168a1c3c9250be22f540ad85d086f327ec39843758a76345c60e43619906312c2d18d1706850d4e4ba8c1c869f026c52780251496286428b893b14922a042e38a9c8137294404d80251496293c08ec873023a287c1a8411d93fa21cc3fe89ab1276285c1a789850d761ac435c8b9f02390d464fe893b05560d3e4388684867733643418a2c865f16f4194c35109d1026e5278a4b148a009404d832918c10b56200830d07e20e24665421b843630ec16a4329848a098452782ab8a7224ec4fe82ab0d621ae423088e10d0a099c38a87fb0fc2254c5ac42ab927626ac57a85b710021fec133847308c229f4178426184c227c417c826d1996192c1c580e30c45098620083f3061a0fc41c48ccb126e0c2c0f083d501ce09aa122c40105f614d40bb8bf3150209ac1c480e70dc62d0a0cbca4b1886291a0a5c5e30595026e52480251496026c4d589990fce1d8c26e85390d76148c04d8025148a) (q (ReplayFast.packedGroup 6 0x18c0e0813f1a5e013c08f803f03360194229806b0a72054c014406b82d221545d585290bca2e7c1ef83ab0d9e1b6c46e84dc80cb00045258063148e109c27f805d00ae04fc06c406394a200040b48a4f000201ac5248063009e286403289451b1d01965228a1915a200a2031c13f1496129c2758a471aa601c4028842705061ffc1ab894300ca018c28681fa80d7293c027806b148a14a407a8a4913fa054c01482dd062a1fbc0f28d1d03f9054e5228ad1149101ae00084a7148e0a0c5258a47084e014403584eb08461ffc032835681eb000429c8a1701ea293c5238a4b009e21944fe85e50a1a21b40e4838717ba10c444586a082932f745274103894e010a027c0011496013c436850d094e0134443804281f30c1c29a851c81b305a40cf404f86a22944118850d009e022c09f8c2f09ea07e40f28247149e17944fe8b3a809f292c43680f90002129c52482310a1a13ac5228571110e250c13d8bef009e293c06c827d10aa0ccc296810281b3292c27587110bca27f43c88d510daa303462a828f01b200142d0866481f329440008a4b1b362ed42f78c83008e352c66084af059e2914118866d01f22f2c0bc8ca51942339428d8d631822322c524848d1c02114c64c804d1c4e325c64f8109149e36ac2ae8dcd041e14e461d85f102a6367c6d881490ade30745bd8ae902e5083e2f28387173e2eac21883df0db2125a0b9c4b702e503e60008283149601442868427041e022c09f8aed03f201bc07c420f8002292c02884270506083a06cca4b051e0b5c1ab835902320c244a1837d01b20e8404183b08493130c2bf42318002291c14180011496291c213805100e2083e253850d149613ac02688870ffe250c1ab41bd82d20bcc02786e2835b21e4278419b94921fbc20541539ac62d4c4ea82a6828717bc64182cf194a2d3c0de8178821f320c5e682a51916325c64f8bb50bde0b3c6528a47148a32d4198810f0be104b66418bcd054a322c64f8a47176a04b46018b53000a195c66c85f0825b0a946458bb5148a327c6018b53195606b207ac539141501a657680f500de01a40fc4001800229241a84127824e14445c1412789aa098c1328aee821b19246d58764808f0b3c264403986d600e2000c04714a20004012852d0a66040e09f81db0a1a21b4026888715b22e345b2814d0462049c0228c1b0ae20b5c162846505de13340b5402990ca14a404d40018206011c29c8a450052097c527813f15a20eac08684610002251442e830b0a22221a026c50d10da0132086c4730bca0eac230828d0b6a143421b81fa8207293c0238a45004a00a409f853915a20eac4fe810308c225143f7885d1a3a1a14288895903ca2cdc0508571051e11941624103827e11cc3cc85e5075617e44fe828d08c216d434f850d16761a1414a8437107607ec0fc886d07b624dc12382431286011456a402980522942026c887061500a652783e5008e14e409f8a47004a109c08181db009a26ac014813f0a1a12fc5c68ad9033620ec2c5404d804a291c023852d0a66040c0ed8427027e14344368887009a2e32081c025008e0f945228103021a1f9c3da810b935621944fe85390a1a21b41a888870616042c26b836f131e1ae42f1816f111622445e4882b105a22fa086c10d179a291c64b832f1ac633ec0818865008e14e409f80250a1a21b41a888871a9635546b5812d02a60d746608c8904c61c443c78a9d1b96370c5c68c25070904b65228025008e0f945238427020614e44fe886510da1434443830b0216083c436850d110e0c2c29c813f07da0fac226814300b620ec46d81e1025a2cdc2c5420f9b9a2f3464b832f021a2ed42f78c83059e361465284c9068e1e946b18cfb0686383431e8e27091a38043d786490fa20a7c17084ad0706387c3fc8b7b1b562402085c20f0fd207f2081c04707ca14e4012850d10da221c185810313561f9c085887910ee263c15984d71a56083a085ca4507ca011c29c8103021637344d58bcd148e325c197810d1b360d446a587e31aaa0094436850d110e0c2c5da85ef19060b3c6c28ca509920d1c3d2851b1c4e12347008e0d0e4e367c6268bcf19821ad43e9836f041d042e3f389ab10e62b1425986090136263c3e484d705922ffa081c1031b9a04341a88d4b1aaa358c6b58bcd148e325c1978d9b0fc62ed42f78c83059e361465284c9068e1e9428d850d13fa011c1f28539027e389c2468e01004a042c13187111c1a2e3459b8b3d0b761c9a085c1031b9a0d446a58d9b008e0f9429c8e27091a38046608e0d07cd040e6b18bcd148e325c197810d1b360d446a587e3004a21b42868887176a17bc64182cf1b0a329426483470f4a146c02383e50a7230ec713848d1c022914081887304921c443c78b83153a09441c2410399822f3c0858d9f020636ac3b0852b0ebe15bc668833f0b4a0a7c17084ad0706387c70687f882a72f345238c97065e358c608815307810ff62d587f504cd01360a68b6500990f9e5da85ef19060b3c6c28ca509921e845e68a47192e0cbc672851b1ac630446458c9f004a054c1f3404d824e01341af43e7821604243b343e58a6a011a169c12705a5083e09f850d08ce0b14236820f01162bb412a81f900de2d421e0c10b08ed0ef620081ba87270c1c1bac4270a3909162958659022e24a4480420f827e) (ReplayFast.packedGroup 6 0x294452280071c023734660870313fa2dac6868c61113a05cc6cd848d04da120c1418bcd1c1a17dc08bcbb50bde36144c88d6d194237545248a4b0c5e35846a58c970c7e13ec25787a90a36312c71381171876367c2e981c30f250246048886d04da06d4665409188a630ec5288703149e02446cd8cc11a96325c5da85ef0c7e13ec2578dcd000e38046868e27036e291c0a48d85132235b46508a030a36312c5e6848d1b56174c0958a911aaa1f8c706852b176a29141228659157a240460e8dbd1b7e2d2419d84b10be906de5288a49148a1c0c56883ab189211843918362800f2924527800714a227ac29c853505e21c2c0d24007948a29245278a51000e2ab452381b7149e2914003886d03920c2c0da826c8393293c5228523000d06de525818f039106d609f850d0b9e020c63c41a594a227ac17887091391001e524899914a21e044f5870313fa1c041b185c91a1a05cc2e3887908c2284444e88dd0af6069411f86a70c9a0a444a8885710b60b8c0da81b71676228c00382a083f7285c46a41f38c0a23220d9c93b0d0e06ca0e4c7e702f9071652889eb06c621dc32741c382562a420d9c2b31b0106b612682190a850696659842d149626ac61b419b88060afa0c7c4d914961f9c5688a070f921a420beca47149624b42cb841d138e056c0f941738bba1d2c59d41538ef202546e84149850609b20a1cc891b8a2ed4522836d1912372c63b412d99b2174400287fe82572ed46c28a450e7a32045f08bdf020e19fc277410f89de3482085c7990e0629143c084d90c562b442e18c4911ba194c230874d0e8e2f1c4d48b230ea2240c38e8721053a191446841038d7e1fd44c340f5862e15ba077cdab0a55026e04d85a0818b1d644e0409b94921ef439286a8811710c4213818e80b3293c42e82670ff61f2439788850a8101561d0840107f1013e01f827a808f00041a84043949e24b443b876c807f0b1c1de40298e3221e4342400194a2293c522803f1492013c014804300021fdc3f38527012606b454a4001949e291402780290002292401f8a190e221e4402187f70fce04fc1458c49008e20ec3e9888f1b1e0f0c178887911561af412887770efa015422f8751018a2ffa023c04f00521e443888c490bca291401f8c8d1aa224b40008a4902d2286402187f70fce04fc2868047025205444a38d9d1156135c4dd8059091230945be806a808f27f423080e10ee9010e0148001009e10e40b684c50632050c09f850d0f221c44236808b03f2091c6248a4e805300fc02780010136010c5278a490fce291464c8169027e242449688650f6a27f401486010b261e742bd859b0a9605241388a6703ca2f744b289df122a279445b80ef108e0852021ca4f009e2914524803f020614d471380010fce326464b850d110e05a46cd809b176a17bc64180471a96330425784a7091a380416780f51b9a30ec1908c8b194a327c6508a030a3636ac706810b10da010c0878dbd1b7e2d2453284b7078a01ac0b2823b099a311a087c7ad0c921f4414f82e1095a0e0c70f87f916f624043f18c03156e2ba4035858b10763472085c5ef1906011c6a584af059e0c846528ca11406146c52487e71baa1c9c6cf8793180632ac4ba89ab0905040e5278001148a00fc6638c6081eb1814259409b949e0004522803f0a72331c630404f94a2013c527405780ae047a035c169104a25645908bfe809f01ac524803f0136013c0d98a44818b0c7440f409b8136013c524803f000201ac50c87e702d2098c06287e710762a12062c72d09ae139204dc04f00d6292401f809b10761f9c542409b9a962ed42f78c83008e0b3c61d8321194a1e846d5806b009e2864524803f1c1a14346cd8a451256373409f8e27148e12340008e01094e21544438169021e2e6c5018dd50a3614ac32c89010d6a26ac6de8b4906de0314236406b94a2293c000809b0716129c035409b948a0004523804f027e15dc01f8a4902da131462b84390a1a25bc10b892b090a0abc67e8a5b0a5e10ac081406b901212d2027ca51149e00fc52480f50fce389c0358bb50bde320c0238d4b198212bc523848d0c5e00047008a450c7a1ed46638c990a72325c04d804f1c1a37346508a031b5630ec0968d55172a362c3d686490fa20a7c17084ad0706387c3fc8b7b12022d540858b4a8137219448f844d08ae026a07ac001147e291a035ca51149e05cc71381530a7238342868d9b176a17bc64180471a9633042578001148e0a0c2468a49007e38045228169110e108c1ec81e5192e05f40278dcd1942280c28d8c3b025a0ed402884eb10da2b2403580f50b1620ec095417d93fa21cc25986850c1a182416e4173800228fc52341538002331c5234149949224243f385c5079e34bc51381c50f76205414881278cce049a0a1c53510a9049e2c68752820705b41418cc306221472027cbcd148e2ed42f78c83059e29146528b4f028605e46558c74807f29445278001007e04fc26a8a4b037a040c027841f084a05a409f8c93167e140c28481c2809f013c4328001007e04fc26a8169149606f40818ab305e613ac093828504ee324c59f85030a1206941ad412784e2049c1394103926e0d8415885110b8e052207ac01f00461ffa035c17d020501961d08cde80c70a34386869d0e8500fe5288a4f148a00045258a4902d2))) (q (q (ReplayFast.packedGroup 6 0x40f28a4715a2170c3cc846118921c8c1b1411d898a10e452f40f981f20472081c93b03f5001e0038a4e81f32ed45228a47179619b42f8409b939e3692003c047000e35dc5228001008e001c04d8a4b046e2944524868703c6098c0f08a190aaa0c7c6c98af28137076c0f1826303c20794081894314a2291c6a885e514a227f45248a191276266436285551b1e2f0427e88ab196610c433286310135001e023800103ca29444fe800710e6016a031ca5101f21a12003ca51008e29140038a4b004a318451f82ab198d001e0008a5113fa011c0f28a491276001c08185390a6a1a14178887710f20acc4ae81ec800f292402389990002294449d81e103c6250c0ed89fd03ca2914523879915a217941d5891508c21a1429c80630bfe16d428e88dd0f6e1f0c2188bc90f8a001a081c1e103c6250c1ba4063948e17943cc8a5113fa2cc428e405b94a2285c49d8684800f076446982908003293c003800114a22914383877914321ad46e8860b15c217ac17887290dfd00060038047000235dc5274001949e000452880471276001c50c8a490d6a194c4d489a31332040c57e87ef0952145c5258733023229140fe82f10a2227740ab842703921e3c42681ed0aaa0dd414b869d027e1a545ed852d0a66099459b808300b6018c5258d6505a5018e03183df0eaa189445688a304b629720abc9dd1276286435a86531352268c4cc810315fa1fbc2548a470c061e5455f898d02ae3274247891b053a1b5c44d84f3109e0a4434989c882a712340da4001949e2914003800114a229244958453149500065288007143207cc0038001148a054a107ca2d120107f64f1899f0d4907ce00381f30a6a294452485170726292a0f9ca45149e001c5238a4914a227f450c893b0d6a2ddc5688d8f08c2070e0e183aa80bf36ac02f8a4e81f32bdc330404d87120c12003c007008e2914026802502d2326413882890506293c07c853504d103e65238a511492292c3438b8f0b2624ec4cc82690a72099c07c85b683db294457e87f51276072460c846083bb21e423082b3038507264cc8a5112762bf43f783fc836b2dec1bd8ba30bd214e4194404d800e06d429c8269009906d65248007008e049c5288afd149e1fd43f781b48387294449d847313fa1e642f2869d18321d1411c8694836b011c528893b08e6099c178887908c20acc4ae8c18824f14d42fb40f990ee07b42304007949e001c0938a4b149203e45288a45036a292c48f87e50c1a18240f985390a6a0b7417f85ab02a21f240a483a4836b285c2594149901a1342093ca4914a2001c5228a4f01f21574523886d036903e65288007149e292452280f91496049c50b84b2824f293c52280070bce18340db40f9824e293c00381c3012329444fe870302922f346608d4b192e2ed42f7863f09f612bc52285e71492285c1b8854516d625140db84b3084e38047068d9b056615ec6b1848d08a6197c3ab8e2700a630ec36f89911ada32845018c110a3602446a986d90dba272a048cc4b0ba603e409580ef152235540488d9f01ea0cfc3e8829f05c212b41c18e1f0ff2077444e87490391077632a8d011b5636c20e4c6511675070e5278007148a179c30681b794a20b742a2414994a229142ae8a48824f29445278007148a29242ae8a4681f3352c5248bb5148a33341a985ef064226440b0863319421f8c66682610a31001e0938a4901f2292c3f3862f1ac22944003848d1c1a24ec7008af91b9a33046a58bb50bde2914527862b138e291c5e68aad0a6a389c61d86df1322132425787a90292326409341499896174c0958633194230444eb8b6b1b36375439380ef1b3e19243c987d1053e0b8425683831c3e1fe45bd8dab12020cec32a89250a31049e52480f9149618bc6b08cc11a96325c5da85ef0c7e13ec25787a9149e2dac6cd851b148a29440038127148e2f342468e0d1276380457c8dcd18761b7c4c88d6d194237542118c4b0ba604ac54887931b3e1c9c71385350bed049e3818a4914961f9c4d58af90f022b441bc879905ba05242e085df0d36271439f82a9074e1b0c48e8903132a2f2410988d10afa1bdc09340f9800e29445228a49149e18ac07c8a4710da06d207cc007148a29245288a4f0c56291c2138b6b01f2389c6608d4b192e2ed42f7863f09f612bc6cd870313fa05cc5e6848d1c1a24ec7008af91b9a30ec36f89911ada3284501851b1b5606dc5278a49000e2944522862b0846291a0dbcc4b0ba604ac5488d550fc603bc39386491b3e1f44626829f05c212b41c18e1f0ff22dec4808b490676043a0a4c70315a20b742e085df138a1ce2048cd630291001e52480910a7214d40038a4b1356194c35886b90bd6293a085c161193d001e0038e01012214e429a8a4f021606dc523886d036906de0488539149e29145248ad102f906d613f8c010b060c2a0beca510e0627f42f287990bd60bc4358869d0dfe050e38f8744821729445248a450f02389c6e68cc11a962ed42f78c970c7e1c0c4fe8b6b09f60bc43408d9b091a12bc4f0887710f20acc6548e0d1876042c4d489a3135610f41908bcd03ba358c6258991066e04ac6b68a91194235543f18a031822362c6b587270286367a0a4cd6b028502465278091149629243f38a51148a05245568a47031e05f20a4ca490122292c3f38a4f1356) (ReplayFast.packedGroup 6 0x8a2026ca15009900fe01f8a48810714b40cd407583d2326a004c931001101ae15d8a4880cb3614628404d93522482023c20f16f500ae3bc8ae11ba1009652880251432013401286b50002294401580471276187c52780651496109c5288c130d89019601280650d6a294401580471276293c6e08bd10ff6200425482f112aa1a3c426404d8002291452780250056011c20086b514a224ec30f8a470c061ad4528893b13fa1c443628d7718c2363c2f28bc107ee292c45e8431009a098c25581c280cb00040158047004a293c528810d0d8900e64548a508057000452780251b760d42012c02b0a7200e4032806b198e0092035c065005614e4676806b149e00e4015800106a229444f58a4b135614e44fe87030e020d8c0b985c710ee21e42308401170e0664159859510821cac56987c7115e163c2f0406b80ca00ac29c8cc680cb00e45258a4f18c2291202eca510b8e0e2c1d08363107e14441db404f94a21c0c345403994a200ac29c8001080200e450b8ce8809b1e642e3846107ee164421440398056294450b8a47000210041798539149e29143cc83f1061a147416a83890862078418589370ce2014c1ea402b807200ac5288047149e21943c2404b94a227b4381804a807f0bf44114039949e2dac015c02b00020d42015ca4f14a2013401f80390002017452889fd1276100417984270056304c0e4885d00c614440f287130e2a013c38a871303ca24ec31082ab14ed013e2d3806b0a5a14cc02785330a5a0bcc2008b8907d616ac03a84d710de0a3c050813915fe05c4100808304f608f4558404f87ee0194099804f03cd01ae02a8171173d017652580250556331a027c39b065501365288a4f0e060bb201fc039000214d42008a4f007e28fc0128547009a0e2c4cb815e807f294443882ec807300040958a45148e293c09180470072076c01f804f14a22bf43f78ad103ba0722027ca4b05e61354193403f80d600e6000812b149604b46d58dcd1b3619046b18bb5148a36142f789911982048c64189b70f52146c6528ca119160bcc2008e0d192e041c7138c3b11b201740b380ef0072292c0de804e807303e437c8d9f01ea36c40a98aeb058e00e426a850d007e12dc487883f1621041e5278a5113fa00040958a4b025a14d408381271502171c3f4412d824604b4023404d85720132096ca4f148e29444918009148a1814439893b13fa1e642f2885d00c6196c33589dd03ca200c3348993024e16aa027c86d094e013a091c00106a22914527812b176a291c3368bcb1876058466085ef1b0a26443198ca11b3613241a38ce50a36048c52884d90002292c179840112760bb40f2812d1b362ed42f78bcb148a291c3368d85132230ec0b086330992330465083470256339428d8a4f00d6048a096c1a5058e21b44118c9b029a0e841d9412394a2291c26c8d631496366c6608a9113fa05f409181670b920cb46e68e011b3e114c71381f28247048c0db410d8b8e0432095ca4f18c22912086c8731501041e17a8d4280d7076c093405d99062914523866d17962ed410d400794961f9c42389a112690006528800100ba292c0038a49148a01ac3f38d0680d7000404a8a4514a20004003877900bf28646e840018002076c524805d149618bc6b08cc11a96001c31f8bb50bde325c27d84af0f52293c02f8a4514a214e429a8b6b1b36146c0488dcd13fa00040f282ed1c02389c4d5817d02e630ec5e68321132236646508dd503e6367c3c98a9102c2041c2778c810ba6312c086806b113a1b4c1b7405f94a2001c02f89ed0002293c4328bdc822f292c4d587e7123e2b1450b84b30c12263c16e8caf0f9205243f640718b2a1a4202fc00103b601c47008d9b149201745258cc1000e294452789fd00be00040f28a45012237340b9848d198e045c0bb8007149e00040f2812b113a0a24135412b82ee2924003805d1496293c00081e514a227f40b989ab186e0c4c18783111685045e0958bcd1c1a045a095ca4b13561f9c0c78482821b292c4d587e7083a30dc24180530db21b7421889cb120d024652888730bce285c0db860d175101c6528800713d6292402e8a4b149e0d8c43c81b314a2293c00389eb06c621e402e8a4b14921f9c4fe800103ca05dc0e281730b2a107407f889c80bf293c522805d18c2292a02ec05d000e2dac527405d8002055c131800103b6055c0008a510a72114c00381e5149e0bb45248e011982352c5da85ef00ba36144c884c9095e312c12a8e271b36291464b8d9913fa05f4650852d0a6621b40b98a47179a280c048851b1b9a30ec2e9812b152235543f180ef03e619246cf81e103c6017c62684f9021d017600081db02ae0004528853904be095466084531c4e366c00381e51a9629245da85ef148a293c17689fd09d63804246817d148e2f340388d5300a202442178b3b1b9a01743a787490a360594096821d02f226446cc8ca1021a1f8c5488c3b02c104360778e0d021905f65288ad10c5605f202ecc970bde18fc27d84af140632846b68c3b0642264202bc05d00ad07ce706848d0e4d055e0ab8a511432291400386b50ef2000467a88ef06120c0c49b41ed86e615c426b8cb908dd06d64a1837482af00040ed8001149e055c048837506120c0c49b409194a2001c52285450bce2f0c048415794a2293c0038a451492)) (q (ReplayFast.packedGroup 6 0x13650c86b513ce0d3c0268b270dfa0f3431340c9880a22f41c58cef12862e6c017818b07e6291c02984310bca124c33883e104ed031e0f08a8a816f02045238427080a1e1c0678cb30aea15ec01a8053113e02e204ac04d142e279c38187991472312448b89030e42268c4ca8491131d01de02f807194a200fc2028071010602dc528803f149e202c50b845310da01dc383834f007202545238cbd02fe11c205bc8bd07120e2c18585230d6a28640be807516ca05345cd83f3005e062c523834b0672281452b80c907360e541ce811305de11bc05b8b00812b1c1c35a8a1700121e5434c861905d6245c6eb407790da01d4229817d0106293c20285230746311435d830b07422504523807d00ee02041368d5d17fa089c10580cb13a208940638113031a062424086ab1a560a3c2768b3480e300fc5278dbb00e2148c1d1817119dd01c65288dbb18d2040a02fc03f1492102401d8a490389017601f8a49007610240e2404f9356358c7068c1104b500fe527804f0d6a292c4d58a51143200fc28b836f0fce093c2028071009e292c0248a51007e145c127809500be1de422081770d6a26ac50c836f0f1e1c0c2d7840513fa1f9c21c83730ae22a8c0fb83990b8e21dc43c823710122e1c02e817f1a0501c66838d2b181214342b2403f809e293c5258a511492135401d84091b76098401f82c700d6374c12783231a0e356c603839f17f5013e528870304fa013c35d80ff0a4601b635886b914961f9c52780e1138e118444e8291083a1f1c3658b2f05660b743d9872e809f1014525827d0fce294438189ab149e27f4036804f09ba135c038854f032101c60b9889d12162e1c1c583890616056202ec9ab00e207ba027c06d080a293c0278a4b04fa1f9c02489c714a227f40c88703135605dc3eb84c502e6227421c825512160f3c148853d0b2a20bc18981cf0b52001418885c700ba0e6c1e483a1059a0b240658297026a289c146862d0fd501b62028a4f009e3804525827d0c5e35840c8804900da2f3463682e50f52312c0f48b6b1b3629444fe8dab0fce3304381863f13560a243cd878b01fe27fc0b88175094a137424683a1187626544cd8b8719ee233c06f8dcd0a9e325c6b68173194230dc4928a7318060c9470681a481bf292c3f389ab142e21cc08b8d2b1066319a027ca5113fa0644525827d0fce1c0c380893b04963604027817313fe171c2308b8716dd01b65278191149609f43f38a51009226ac3cc8597141e3104021844f0502095449a81f518d2148c1d1836902fe0a6442584dd02e20e841118811107e06ac57d8c0f0ae203ac06f803503a601b20c8ca4b04fa1f9c52880491356291c65f81910d761ae429187990e06292c52780e102aa120a0c8ca4f1496291c02485970f3209f45288c6107f6095414082850ce60a6429183a3049600d40c8818d080a1e1c5fc42859496291c2cb879918c20fec12a867301990a0652585970f321c0c4fe817304a909f66c68a4884ef19e4066426194920bec581424f8d6a291c3ca824e84b733340d241ab942e06ac3f98cae84ab292c3f389ab03de1072128c873164e29fa127ca4b125a294402489ab1ba6065c04a87cf1a51092e28b824b0d76148a125c93b1356145c63485b2834b0d940d242458e061d2414d889d02aa27f41448a471676109c6694147914a051c41d88ca847f20043fd898112f6099a11bc873046d073e218891f039d08f67068e01091a1fe42a8415593fa1c0c2f281548477076424e423983ca1da413442378b8e2392118c3a11ab1085e337824e838f178c16e41b38c9224045bd818f9c1a12340af414f999a085a088c905031e066c0d940a794961f1c59240878076105405388eb003e021c0a78111019d029e16388eb071e04ec0d081c7014e14041b34229949626ac45c8ad30b1d087648f87de843715c446b40d1898a04fc068896e821f2edc62585f3088230ec0874217831e31ec10b42198ada1f343c5889c842f03d40d9421581fa03ec1b941f1976e312c5238bcd147a00640f884ef1b51084e3178a4b1b923714689856d11a21f52099c23b14b504b60968133172e249408a41f1979a042e61d810a8333312c67b8a6d174a2f520aec213124a29ca0acc1f105b62d0a0aac15d02b205543cc8198841f175c107421397960a946e78a46841f2f2c5238859186229b2100c5710219013e52889fd009d07fe63d81c9183907f64d7868083f71de45c041f3945e13020f6cd85145d07a60b78a2e83cf2d140eec54d19222d4a0e4cdcb1b86195a095cdab0255066e48080f50c7a066a095c12b01ea36c41bb41c5858e135461e8818838724040d941bd9a4627520d2c649034906ce3248b7b02bd06a61d48d9a82cb0bf41f841578be61cda0a4c14917c6055a0afc7f90b4a057a013cd61004d057e0af816505d1069648087d116f6057c3fc81650669066e6cd8c7a83332344148869b0e89063e6d5815680cb320c032417d89ce0a041994179801a07fa0b7cc6d1afe314a0b2ce1f049505866ab8b9482bf389c14f41578f5614aa0a9c51b0a5505263d587ae82670584319412d990218ca095cc891b41049e4f68a9682472e2c522410d8a22256c23440b9817207b2083c31514a10196032821a81f306a4528409b80ca026a077c16f14a102860118418805300a452840198032) (ReplayFast.packedGroup 6 0xdbc1fd853d0fb20a3c5fd80050cf21e1a03acd6300da325c6b68b3b042632843a787a9008e300c085811502760c6a038c04918962f2c63681f3005600ec6a584af176e000c5288a4f13fa1c0c31f81e900c2373401780350012001c29c853500ba012c4368e011b56194c5e0878905e226ac4d189e713c2358c33d85d7187604b46508a03008e14646018b9702ba1ba40a68c9680db21b403a814d12820e8403e8bb10ae208ac117848080c300ac0178003149e001c29a805d10da01b402f802b007a132c030406d94a221cc3f883ab0e061514518894501290186527892314a221cc4fe81550bca1e640db845d0372209a015c007000614e4527886d14a200ac35c86b108c20184001853900ba293c01586b914a21ac4036862b0bd501b6202856880c3291c65e805f0e0627f42f5836305ba178c3918b3a8057001c02480030a7214d402e8a4f009621b42028e011b562944625806d1a9601dc5238bcd197a356c63681e900be07cc6b68c970f4218fc38189fd02e62fa427780611b9a01c46b187a900f201b46a58049189601dc5e68c6d03e6291c00185390a6a0174527804b000e21b465e805f03d235b43d084051ab629444fe870302e62fa40308dcd1b56325c31f84ef0ad201c46b187a91c0200ac6608ca1008e300c5398c3b19ed01e65e089f31a3a30ec67b8a73196a011c6018cc104ca294a038c405148e000c29c853500ba293c02589ab0fce34ac1b7850d011a01c2030c40500ee291c6ad800700ba000c29c8535149e012c52889fd0e06109c3f883ed10e61514419883b0ad223fc2f38091036e15d42bd805301720d7c07e806105ce096408f407780062944527807915e221dc29c805d00ee2b443158461178a0bc42f287990103306434e814280f3000c29c805d149e294403b862b13fa1a0203bc4050ad1011e608848d1c1a27540238dc90221011e6088d9b091a38340b3804680db001c00185390a6a0174527804b10da14cc29682c705e61354043817102ea0c2c1d0850d1ad1012e5288afd05da1fd43f78bc4800f000c52880070b8e14d402e8a4b0a7226ac3f38a4f1b56219443b8879195e0acc4c782ff080a0a4c5bc8813009600d40368a5114961f9c4d582ff0ec60acc1b78d2b0c562d82036ca4714a21b7c0f98a2f0a1a01e2025c05d1496000c52887e70a6a14e40038a4f10f221dc17f82b30096291c286807680971014528805d0c5615a2003ca4f0006294429a805d149614e44fe86810dbe07cc51789451076012c202836313ce144438180390fce271c4d587631b56001c523806d007600f401a802f00f2259415985e3059609344688b3b00ea017c1d082bd078e336a036c00314a214d402e8a4b0a7226ac3b1870300720d8c28889e713fa1a040038a47128a20ec20287e70a6614b46ad80770d761ad4159811f0bc60b2c0368a4704fe09c41118221040e087c07b83730ae2162c266847d08260a6c0fa808b01e501b60368b3b0f361b44171893480f3292c3f389c7145a352c41d804b1b3629444fe870313561d8c700862f1ac20dbc06f83730aca37340158cc1095e1ea41b28649031e2dec4808dd5194235b403a83a100f101de0018539080a294429a805d149620ec4d5876306de085404680ce800f20ec4fe8a4b0fce271c38189ab0f320de42cb844f125a18ac0aa85e5000e24d40fa87c70d4210741548217165a0a640eb8c3f04fe30243e783730ae20dbc57d86bb044609c2038c215019d01765278a49000614e402e835080bf05fc0a6405d94a21c0c176404f86ca33340d9404793aa054c0a786491b86011c0c74045867e04ac0c7403f89ae0b6a007c8dd0a41002e1a2834908fd000e01f80030536293c007800b0d5e02640228a47084e357c03840459492102401d82f3106d003e01f800b148e32f45288a4f1016000c007800b0a9e291a007c70316d622cc4fe87490d3609142888b1302e20b141d082311ad2250a005ca51149e0554001c003007e293c005800f148e109c6af803f154d002e01f80030016294401f8a4f1016000c02f87ef0fea2f14022803f0006017c3f88523074605c4677404591661e643918c488017291c213800b1abd003e6dd8a51007e202c50c86b5140a038402e8ae70fe200fc0be807508a6046420288e51abe05e41c4883501060c2c01780450316295c0668b0706960ce41cd8395073a044c177846f051e20ec0fe8146801700fc524840900760712001ca4f00ee18fc64b800b14a21c0c02f803f10162dac45989fd0072366c28889eb02e61014700856d01021ad450c8a9d0f1e00ac41d8945128e2edc229886d091a07b46b6804d1b9a22f41c5830b1b5603240078135000616246a587a101c2291c5e68a3d088230240858bfb196a135c501804f09b90206528803f101627f420280eb00ee294401f880b0e0622cc02f8545128a251c2298095148e32f404080c70741020601f8a5100be01dc4058703116615144a2894708a602545238d59018e250c639803f00ee2dac528805f10161c0c4598545128a251c4f58453012a291c6ac86f5197a21b441d840513fa05cc2888943052a02046b481b7059a02dc10a84d70b9a03e420285cd072e048c64286a3085a1c6a07cc39705223214474857881d722f41c4838b0616316c07f81e1019103865288a19153a251c4a2861101f1)))) (q (q (ReplayFast.packedGroup 6 0x26ea09ac08114a104b60968a508257023400185770a1a00ac4438da6824f293c012840514a2049c012808d000626e45cb8ba1026a30bc09f85270a1a07940fc807d0c4a1fa43428b3b0b16251c4a285e3011e0a340958aa4826b00945288003024e269c096c1e50102018a095c2930099049e012808d00060e34617813f0a4e14340f281f914a201f459e8ccf09dd045e0d181a708fd044e52881e5010216b2081c1030459043e4398a50820b01f4082410b8e2201f4330410588e61982081c08d0055040634d855b0e7503e60068015185503de52788730bca08ea070ca4b148e249c52587fd148e28e407040f3979605bc45d8d7f059e32945238cb506622ba408a8bcb041d03b652589ab148e24b4515819681d7293c2f28d090b321a82072c0031a9e0c2a070ca4b1356065a06fc7111229033652488c713b1031e34d87590e810306524800319c6253c6a7817500d609ea05eca13135a280425040ab815603940828a5a816f29440408a8c81330264528409f999a2eec61681bc813302043444095813e080a045c003011a020404c80b70132022c5238a1700060204081893b149202f40f281e103c635d404a82f7146902f604c893b142e000c046808115fe144433b8873149d02de09e850d16b607e405181e503b6090c59d80b70142178c52740b7942e1a144398a4e8117285c001808d01021e6405b81031276292405e893b142e000c046808103ca076c6ba805b012a21f443f82930566022c22440bd95fe14446ba85cb1006132c2d5803d09ae04e42af40b78f32285c001808d003e006c040813d0a1a2d6c05181f903ca076c0f182430e822cec34e85df1712028434285ab0892135c1498bf88143143441d82dd1afa10ca04cc099000602340408427005604f42868b5b03f207940ed81e3048606d44a18bd7167614e431d8bc1149e0a4c0e34099948e1e645238a4f010f000c046813d0a1a2d6c0fc81e503b6021a045c0810d3a022c60c4095811a2bfc49b8bc10b5a03b2048c0030049022e0a081ea810f090c6244049813e0122040c9fd149d01f64fe8a4e80f324dc58b827a80ef0c2c4a7407591fe106a038c02100460074286858a80db00942868169103a274c08f8d3b005e0132030c0350382036202fc02517fe0136001804c80bb000c678804d934e0af449b404b8006078458a4049814a07e2023c1010822033a022cbcb148e320c0f38c030bae00e66558d3e8057078409b4029841a16c200cc4fb099218fc64182ce801f021407d80ca8017059c6168ccc800f0d940e1400598fa055c6358c7a8007293c5b580030a72293c0038a5110da00ac0028a47005e017c38189fd00161ae435884610bd60d8c16e85e30e462cea005c005148e000c527800710da00ac017805f14a227f4381800b017a0304007883b027e143449b82050e9e2cec2178b510b9e0a2412c827b0a261d0a007c02b0016030405e805d000629443c08005148e012429c8535149e012c003886d005e017c4fe870302e600ec6a58c4b179a31b40f981e91ada1e8431f8c97080a38046d583e30ca61e241788681178237344d589a913c2049c43b88791506358c10c82c50f5230ec67b800f14e6072c09f893718dd003e65a80471806330412e81fb16a214fc572400b800a291c02480030a7214d402e8a4f0096001c436802b005e017c52889fd0e0605cc01d8d4b18962f3463681f303d235b43d0863f192e00d42138a3d080a38046d58bb70032042c2778be91b72280c014883b128a251c005801909de2edc5288a4f13fa1c0c31f8d9b009638046d58c4b0fe221cc5188039106601342b28cc109ae300c21f8c3b0fc6043c6b18d2102a6066c6148044801737340078cc10f1e018400c85710a7226ac005836f0d3e1594370859507e901866b18047187607c2014c02b0076352c0248c4b000a2f3463681f303d2291c00185390a6a0174527804b000e21b4017805f1ada1e845db8a5113fa1c0c0b98405147a325c0858db9140618fc7008dab07c6194c6e689ab1ac6011c61d81f0800b00ac01e8007000614e429a805d149e012c436840514a2002401d8035005e001435c86b108c200a45e5805f0e0627f42f285eb06c60fd459d883b12ca18ac4bc89e70aca0b8c00c8a8704021a8a014c049000a1ac4527800314a21ae423086b5198230ec0308dcd005600ec6a5802f006a00f400385390a6a01740258e011b5618fc38189fd02aa1e642f5883b12ca25e40368213035a325c0b986ef0d8219746258c6d03e612bc67b81e9025a3284501800e800b00ac0178007000614e402e8a4f10da2944002805f075600a4015802f149e001c436800500be29444fe87030bca2cec3a78405075d00a6568862b0bd5002e4d5836f0016115409a863a801f12347068c4b0216300c5c88111173a17ca002ca4f00ba000c52885390e0627f42f28799000a2b4431585eb01020bc2002c02b005e00d401e805d149e001c5288005198200a441d8945128e01b40708879001d00a6001826314a2293c4fe8703005600bc01a803d000e14e402e886d17821e240148d8f00e2053405086e880e30eac0074005976e01245e58799149e17940018a5102aa27f4381863f189631b40f981e900c23734015803b1a9600bc01a80070a7214d402e804b10da10147008dab095e01c441d80751356) (q (ReplayFast.packedGroup 6 0xb142448bff075a13341dd80bb02d602ac1438121148e11ec34f817e829f01ec02b828e81ab0094001808d080a269c0f083a1005e033c1c4806706162ae4040850d0fd20354024811e81ab000c012813f011a14340fc807b00ae053a043c289000604fc046850d03f2012412080870342291c26686068097009458c81b91572023420a803b009621ec033812d0a72293c1c489f11af2033c1358a9f01aa31820e9c1d3004a253c52441b98d6a06e20e9c175004a026c524413793122bd46958cba819704dc4c4405b80b600940e9405b804a032c525800310da269c49b8cbd00b5074e04680030a4d032e5278a21021e1b143fe8a2103a6009448f810f11e61f741a88a4911fe023409f80910fa614344e880cb15da053a0e9c6b5027a122c14d8a210ffa043c48f812701022e0c3e9850d021a2a842b18a4909ae0dbc5d78829125e0f3a0a0c177129d032658680c8810f021c5284015802a328a039c073028101166c28044820f02040834079800601e2081c0030885026e001810280cb026c032412b82560092014c02914a1049e3648126811700940458a508057000c01541cf81022dda0e6c1e30d6d009e0f186b6800b001401341cb800634120e3cca5136e23320dbcad1036e0a320c3c8c3118a0f2c10b89a3030d0646040819080cb312c2eb8064838b10c447683f28387265c13a41c182ee09a20c8c19116ed000e001802481c30384528405b80b6294205ec0bd14a103360668a50829b053452841bf8bf62942073c0e714a1042e0858a5081bf037c5284105820a2942050c0a114a103b60768a50810302045284043808629420decc4914a100260048a5083732f4452841b78a5229420dac87114a106ce1378a50835b1efc52841ab918e29420d3c85314a1068e3da8a508337263c5284197995e29420c9cb9f14a106463e78a50831b2d9c528418b922a29420c4c4dd14a105fe2fc8a5082fb2514528417b90ee29420bccaf914a105ce43c8a5082df2794528416d8e2629420b3c71514a105764358a5082b724ec5284159941a29420abc94714a10556012800303c6353a0a7c50d15a9036640e80d8823700d454740fd804a1aec4a740f7948e2eb452740e193d2286449d89da80b71c440408a4f10e6016a061c4bd1815016e5278a470c32016a05ec3ab0c2102ce34d81cc81530c443d3405b948e2c243bf402d96e62942007ca51001e21cc527400f801e00940bb827503c2078c4048a51010214d45cf8b050512285c512805b16be1a143f4851113ee251c4a2896f098a04fc1a08453090a121c25d846701c2048449c8949081a10845d380b308d600bc01688051a3d003e0078a50814f05ec01780d70315003e29a800e80a308d4042813a801f131450e80a9014e003c028878f01022a3441d897d02ee13844b98a4f149617742f1891f14820b72054ca5110e6293a053c0a70236114c52540a78a6a293c2628a5110e6287405b883b001e029c48f817709c2292a053c025149e35dc2628a51143a21cc5c18511016e20ec2b186b5012e0f244b787110f1e029c1e989bf0c1e0d54321897b11e5029e5288a4f10e6287405b80810d1a08446bb84c51076003c02886b50e221e3c012813f02ee13844b9894712f6292c1048b27045223cc3b9821d0c862d82014c7110102323a007ca51001e0c1c5258a4f10e60f5c01283e90b52046c17d8a49023203dc04080a70e22292c04081bf149e21cc165878f017a287439f896907be0764129869d164e094463283cf052223d447e8807134a2b1c36686c714ba00a43b9400f829e009452780a9148e0c1c52582fb14920f5c5668a511aee2f9c495883b001e1434061896f01fa26fa0a7c71114a103de0ef88688187143468f40a98bca293a028c051149d01a6527805194a2014430e861b143a21cc16e8a9c80a300940618a47015202446bb813f098a10e42868d97012e25bc0288a1d10e624ac53f87dd17a6023405140519496109c02880691a3d030e49f87110f223124012850d1aee0244262813f1b2e10e404b8c2503f2021468f40a9927e1c4404080c3148e02a4491879101ed030e5248025081200ec061816d100a207453d4097898a04fc04b896e824f294449d80b681cf2194527407d82aa13bc0a78a51004a249409385391432101452780e707120e2c1858c5b148609ac14485c708d6078403e802f019220146308a4a81cf049c29c802501ce2924492814f02aa293c20289b9114222f42188a4b135623e20aac50d02b629444dc8025000604fc04689a7177207e40f280c5149e01f46c8414f94a2285c093414d949e17941e58b6681cf039c52740ed8a72286413440e7824e14e45288a1901ce078454540e7824e05345288a19004a102429c80ed13e220d41f98537086205d413586ad0512039c6c340ed824e05345288a19004a102429c8269080e09b4144889700760b542b4817502322aa417983a10c9603b407188a0829b049c50b8a50828f285c5284127804a049c52741438006044c33b85111a7104ee323813b03f1050603d8aed0c8e04ee28881e50cc1030609f8a490f9603040358936824f29440938865027604fc00189b9172e2e8462e808d134e2ee428681e502262f740fc883b137a18942c58b3b15da178c16e829300be064c20280ce8277049c3c28a51024e219452741379a56) (ReplayFast.packedGroup 6 0x288c0d9808101c2016a00ec01d002e008601285350052000c040800f02ee06d40108025149e14d40bb80ff036a29240148081158600f42298a4b0fce26ac4b68a25004d008603186610b5a144441d83410042131409f8d1b0066055404b808519c204ec0818079015a12ec1c483ff09b5009e4da80cc8043009401a8ac2803b00940c28a54802f0094046801d002e0f240108075005a2c2a006c04b0a6a00440f28435004e2a4c0068054805b009402585350022000c0008937134d0086025800f004a00840258029010211e41c4838b015e009c03180250096008423c8389002e0f240468405019e00b40008936805b0094025802108f20e2c1c4899701d9009e0f28435038500860128017079200740258021001e012a010c535004a000c046802b0232012c0408393002210141e880cf062220240dd83a1149624dc02a8027063a210c4248647152610bc06284351675005e00b8025149e023402580290102101429a804703ca07840f1812d0fd2198428882df058a318c5528cf107760efc06e838907422a244cb8293097a0194010839314960b2c2f1802c808f012c29a80470132293c01486c5015d02660098269030a003c02a406583aa01942f64055809614d40088054808f00940258535080a2a4c1398021030a060c008827b058a06ea00bc0170d9214e40258013008e09a202ac025011a0e8413d88a101c6009a023c539028e00940258185097220d200bc02503c60784046804b002e051c2028809014e167200bc04b0a7224dc0a380108027004c00b81e1038500c60128415011a00c4025401d804a02340258a49082a14d417d801d0a3a00c404d802480630c0401880d6803b00945248415011a0274012804b0042292417d82a30a6a1054160801d06fe011c0c281830742015454d845b085605ac24f82b504f22c7a023c0250582012c1518415011a09d4032809903c209e40b58a9b075a0e842828031008e296a04ec3c9019e00c404d4099805209c4135853902590196298828704d50076524801d009500a601480e7009500a601285350132292c0468405157202741c884790cfa02a40088a49126e293c0b9817b00ca02c40148b1f0386038c0e64065949e292c29a8a4700ca12e423540298c6a0a5c34e8809005210bc0e640b18a6a0f4406d80d30c96265a04ec10f149d026604c810f149d02660128b0d0a6a039c02540938a720712028c05100b500e60128c1d00723482037c025080a16a468a8312802300940088017061e20d2021ca4f0086019605e88a680a71b240ab85ac806705dc0684021801e014a00ec021003a0b0c124402f83ca076c39c4001805e00cc000405796da0422002cc8314da01944ea81ff0009014e02580571442057405b40078096293c6d5863d000d014602586c902b62dfc04c404d80061e3c012804b149e2d8c0e7809d148e024c52484350d9204fc040805102fa2e0c28887db01f6021409d806f1a72095c28f805316a2078414c873f0bc60c7c12a804c813b293c02580250d922d8c0018085086a04fc0e58791010206f4123813a8127009401d84091009024644988810e1d023e48281488113292c3f3841c80e704fc01284d7137622d42b8406982a62f8c1a64061804a00d410d8c8480b701b43648091015e00944108a49027e039c030806900b61fc402b876b0ede261c0898c59007e055459b807280c30244012806d00c2098c4d34073907e0222030c07300da1b2404880af027e039c085851102aa02dc0ab883b010200940308169094e2084524808f00da215405780e7032200940b48bab0d92042c2888155016e10d42538821149e037c2f280c9029a06344418885111206bc0d685850cc5023e1398b371a7215c40448093021a11bc38780b511ba00bc05f8c8504f6220c05880ea80e700940368a4719f2129c36480af01ce042c28881551b260134012882100da1b2405780e7016e20ec0858511149202740448a4b0fce1392026c10b0a220204048813f010a01cc09d808f00de149420283a1009a0ee2036c0251042129c0b480af00da14e44bb80f901760794073814701022d7c0b48a471756076c0f28a4f0bca062c064814d031a234c0b18883110a313a064c431125a292c3ae8943126e0e241f740bb8a72101a036c02500da292c3ae813f1496009405d893710d902ee0488b5a813b00943ae84eb010202bc07384a703c61fa449b894307120b6415b809d13a501b60408025104229243f3806c816b05a409f80d9023e02d408b406d812204fc05780e7004a02344d3850d080a07943f4866100e201b4446889115da033c0178c8509ae017a057c12b009502ae35a843e8113009426b89bb023615c2043cc3b1a41020e6418657046618da033c0f11495017649180f680af05f40ab80868097009402b804b00b9015e012808d009600bc2028cf11506033c162808902ea019c02b828e80cf000c286813f004a0234024819e8097074c04180251572000c05586c90a72269c033814707120c2c135828903ca0234293808116be256c2028a43149e078409f850d03f2266459e80c70192292c3f3804b18e102ae4d381e5026a018a043cb2700b5020e0128003134e023403381e1080a0e2404183a1061600bc06780d50a721b241358a4f005e021c1448003027e023428681f9015e269c0ed81e5029e))) (q (q (ReplayFast.packedGroup 6 0x340258081005200445af8b7f0002291c2888685107605f40ab8aa1003e06442da8cc1176e00940018c8300022f2c6bf82cf002a31b46cc8ca1136e01f464b88bb189601143d2800d00960204014801116be2dfc2468e0d148e1e647008a4f000e062c0058115010e058200fc025001a020401480110d0a055c00e84090002291c3cc804b149e03dc2f2804108620bcc1fb8389003e0a4c66b81070041007e00f8081005200445af851102aa09ea010c4371575007e6718024803b020401480110002291c3cc81470d0a05f40ab8a3900ba293a00dce01047a14e40c74017802200340258001148e00a40408147034e1a14309861719ad0056006804b010200a40088b5f16fe016a004c00d0002291c52780090f3217940258029010214e40ac809301d6231446080150002291c040869b0dda04044d185588027358c5258003190600045e58d7f059e325c45d8d9900ad00166438b7b0bae001407a4011804a000c0f2808d185d003e0258905011e31ec32480f500c50036012800d030a2952006c00f004a003400880130a6a33ba00ac18719ce0532008c025001a004c0008a47149e179429a879900520204525892d05960f84008869b08ba08fc00a81811a8e11ac6a284450712131a00ac029149608fc0008a47125a14d43cc8a2b0b2e0fec26780890cf229240128059081200b2008c001148e14d43cc8081005e0702006c535001a00040218a46801b292c183811c8003009400a8029000602040468001028e143457f80a303ca04b4342813d1a6e02840ce8a4e800300040258029010200442888b5f086a004c0064011804a00042028003011a012c00a8023003e006c014808115fe07840f18809088e05142158017004a00040258535002224dc0f181e11012111c0188a49080a167c5258a4f00de079400a829b0052020436481d5051207640334017825a1fa4061813d05be3384099813a8003000452580150116005400f801b005202040da8b5f0a222dfc68f4001802e00740138ac30002008200ec01500ca00ec3f381391356122c00e8147007a009400a801d028e019401d87e711ee1aec35c80370066023401280030272007c01480810276050c052817d12ca047c082851100c100f61b78d2b08a900de0128003002a04e401480810002047c052813b01190076012801500d600ec3f3813913560a6c0248539003a32f401f819b149e271c1e5803c803b0094001801515d2325c641801718962ca45a7807d18760b4461a88bb196a019400e894f1a9600dc35a8cc118062e4435c84e3068e280c03580490a723734245803b0c5e1f9c7008139053600a40198a4f1b5606ac31e81a301de099c02783cf021a25946c186f2806f0094032801500d6012429c813913560dbc16d805e803b0054032801700d6012429c8dcd0916383401d87e70036007c24c8e01192e000c6418ae909c6312c5948b4f00fa30ec1688c35117632d41a389ab04ca1aec6608055019604dc601803703521e9400e8859183a058404f800680d707840b881308093009400a803b0fce000c4d58029010201ac26b81890d761ad411c80ff01f22d7c288804704f6000408f8049011901ae012801502720b6c032805e808f009401483890876131a01dc025000604e4524806b19c61f2c01d84d504f624dc023819480cb00940018015027226ac014808116fe24645b8815b024e2d7c29c81e502da059c0da81931516225c2c085b3031205d452484d71af601640ca827b008f01fc04a40178052005c3c2805a802f14e43648a23002d007602385d2802b00940018015149632f400e8303126e269a031cb7b02bd00760128015149628d400e893710d900ce0128029010220ec41f807f028500760128003134d005e0288a60802b00940198539028e0074524805900c6009401985390d92051c00e8a49002e135c4078059071600942048c2302ca005431180e3163d018e185894e80b300941c482f9184100760128033003a005c4b584d702f2360409f803f00bd005e00e8033002e00d601281790a7226ac0148a4f00b21aec4bf8897047203fc5ee894f149200d40d182b280b300940148189131620043fd80ef0a22030202ac151025e05f43104033804a005c0148785027e00cc16d805e806f049409481968067007401b87e70066005c01489ab09ae135468e836f033605f435d86b9047203fc08280358102293c0d5803d0bc6220c44281b0806700cc01a4037804a00a409f8a4900d6030426a803b081201dc288880500fe21740df8036806b009400189a6806700940018c83006a312c594807d18760b4461a8d99003a005c0148785027e12347008e0d01020794131825f0fd2044c4868cc1129e05f40ab8511136e32845248d4b140618bc02a8b91149e36ac02c81b700662f346e68cf7011a10140388111198a07e404185f280b3007400b802904be14cc296811302fa02040f2890d0a22016401e888a80b30094001894f14921f9c09f89ab0566066c065836f1a5e329c529840d015a34ca02acc970006320c03e8c4b18760b4461a88bb03ba03a4023ccf7176e06dc5e64035803a005c01480350a721e14028806c807b00a4040814b149d00d600e805114c100ce527891f0ffa00a422b805908b2335a00ec027003900b61ee827a804f0504012401d802e14d400e81810506) (ReplayFast.packedGroup 5 0x12c5bf813f03f2031c61783510182101400b859713561f9c65f80050a72011c2a4800b1486074401f85c4800f292c436894300f2290c14981070a7203aa002c025000600140468081001a00a40088b5f0a22012c5bf813f03f230bc06084051b06000452386850fd205f40db83d10246274403d80b8800b0094006804b010200a40088b5f16fe38040018c8300022f2c6bf82cf192e0064523807d002a312c636879911763664706848d001229246a587a1003a1a140be8157036e2edc00280170b2e26ac3178dcd016630ec07981991406001c00680150012292400289ab0002291c2cb80810052004400e868510762d7c288804d015601cc5fb40079982011401c8b910be6003a002c00d010200a4008801d0d0a055c0048a490002291c025817d000a373419e8a4e800b000c64b8c8300022f2c00a8c6d117635fc1678d990012352c00c87a11ac6008400280071982358c00680810052004400e868502ae00245248001148e0054025817d036e2edc6a5800319062f2c6bf82cf18da366464b88bb16be05bc4ef801b004625c44d489a3002619ec3f18a6d0661008e0128d630036005400686b5005200045238191009a292c0408011003a1a140ab80091492012c0be81b7176e352c3cc8c4b0006320c64b8b1b136616e40798be91779001e00680810052004400e804b16be2dfc2468e0d1c02001a010c7a91406072465a401b804a005400686b5009a02040148011003a1a140ab800914920004523804b02fa06dc5db883b1a961e646258b5f16fe14440018c83192e135c4b08be513660e040798bbc802702040148011003a1a140008a47002a003435a815700122924025817d036e2edc0018bcb18962d7c0b789df00fa06244d489a30cf630ec1564005804a358c00680810052004400e868502ae00245248001148e0054025817d036e2edc6a58b5f16fe1234706800319062f2c6bf82cf18da366464b88bb1896380403e8ca1008a004c0e38c1113aa01a400786491b963714002801a803b0094006804b010200a40088b5f027e144429c86c90042002c01f8035000600340258081005200445af8b7f0a721b240048d4b192e00045e58d7f0032320c167801518da36643d08cc11942280c0a38dcd091a38347008013003900860048d4b192e00045e58d7f0032000c64182cf002a31b46cc87a1001a1b246608ca11406051c6e685391492012c040802900222d7c5bf848d1c1a291c3cc8e01008e1f9c009801d949e36ac31e81a480170094235893701c900260128015010200a40088b5f0a22102407e801d001614e4364805900120bf44f880e508d5002e00a801d1b9a)) (q (ReplayFast.packedGroup 2 0x76c61740018002291c0148081001a012c0088b5f000e1b240c88053012200140068051000d001600f8a4911ba0012003c08100520034025801116be2dfc02d8025001a012c040802900222d7c001808d0056222c20285110002291c0aa8c2f000e00940008a470f3200440408003011a00340148b5f0a22) (ReplayFast.packedGroup 0 0x40128003011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000080900000000000000400a0086000001820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000080900000000000000400a0086000001820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000080900000000000000400a0086000001820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 60, 85, 86, 91, 101, 103, 114, 172, 175, 183, 230, 235] 0x840000000000080900000000000000400a0086000001820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
