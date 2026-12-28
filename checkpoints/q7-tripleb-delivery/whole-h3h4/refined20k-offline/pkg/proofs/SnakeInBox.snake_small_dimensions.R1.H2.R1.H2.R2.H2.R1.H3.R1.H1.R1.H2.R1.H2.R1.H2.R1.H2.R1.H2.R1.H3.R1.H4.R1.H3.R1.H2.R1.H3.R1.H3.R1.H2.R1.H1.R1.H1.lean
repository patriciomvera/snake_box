import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762d459833) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1141fb)) (.fork (leaf 0x1131ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x15a2a452825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6985b)) (.fork (leaf 0x16228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc357f2fc)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x14227448821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234467891)) (.fork (leaf 0xea1942a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x87)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c718a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbbd702de)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45b839) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c457831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcad8e240)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc59893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f478881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6d66234)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1942682d) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc56831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e81d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc758723e)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629c51883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc588af) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c63867)) (.fork (leaf 0x1762744d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xbfd782ee)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x10e195) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1101b9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea35462895)) (.fork (leaf 0x15224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c456831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xced96242)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc59893) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb4d62234)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15222414809)) (.fork (leaf 0x1622bc568a9) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2744d895) (leaf 0x12964b494))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11f80e)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xde1ac33863)) (.fork (leaf 0x16a2944a835) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722d454839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a855)) (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x121892)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c460881)) (.fork (leaf 0x1da2c45682d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b22644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13a2644a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043c861) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c457891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x120810)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e29c4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc4782f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645488))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11e80c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea19422825) (leaf 0xd0d9a244)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xba15426845)) (.fork (leaf 0x1e62d459893) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439865) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11a804)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1171a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e635469853)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12222408809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744d895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc4581300)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5702e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a3144684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746689d)) (.fork (leaf 0x16a2744c895) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822e45a899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235462855)) (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xcbd9031e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d432855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e478881)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb7d68236)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45b899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e634c49853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc7d8830e)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc53897) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc0d7a2f2)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x15226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x122814)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15a2744688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xba15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc59833) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c71863)) (.fork (leaf 0x13225c4a889) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb5d64234)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc56891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc658523e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629c51883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7506a)) (.fork (leaf 0x1622bc5582f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11d88a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22e454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722d44c839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746a855)) (.fork (leaf 0x110a1f) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d432835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x85)) (.fork (leaf 0x1da2b45282d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22844c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f22e45b899) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3646a895)) (.fork (leaf 0x102181) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3345686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc9d8c240)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43582d) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63746d85b)) (.fork (leaf 0x16224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635469893)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc2d7e23c)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be33c658c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1722d41c835)) (.fork (leaf 0x1762d459893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c244)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20230440841)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb355f2bc)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac3282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10f1f5)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e635469893)) (.fork (leaf 0x1021e434839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc3d802fe)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844e821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4888f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d452835) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbc5712e0)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822e45a8a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235462895)) (.fork (leaf 0x18622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1181ed)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219431825) (leaf 0xcb58f240)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62dc59833) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x2023f460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11b806)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc758730c)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1662ac51883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xc05792f0)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0xee1cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0x19224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xcf597242)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a32462845)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d197) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5563234)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f42e83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1822c4578ad) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11f88e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2d44a835) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6a054)) (.fork (leaf 0x1622bc558a7) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11d80a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437869) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1de39c678c7)) (.fork (leaf 0x1f22e45a899) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544a855)) (.fork (leaf 0x10ea1b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xcd593242)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744680d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a835) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722844c889) (leaf 0x139842))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1722dc54839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x120890)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e88c)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de3446784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2ec5983b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d4598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd159b244)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19a31461845)) (.fork (leaf 0xde1a433827) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235c69857)) (.fork (leaf 0x1962ac45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429815) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4561234)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744d895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc4d82302)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a432829) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d452895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ea1d42a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4e89b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3646a895)) (.fork (leaf 0x18624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x15a29416825)) (.fork (leaf 0x1622b454831) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x121812)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844e899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44888d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d432835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e460881)) (.fork (leaf 0x1622b44682d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1722644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b839) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc54831) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1101e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc8589310)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646a859)) (.fork (leaf 0x16224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc157b2f4)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3544a855)) (.fork (leaf 0x19226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x114a27)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda19422825) (leaf 0x122894)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744688b) (leaf 0x106605408))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc32835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b45282d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1422644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb6565234)) (.fork (leaf 0x1f62ec5583b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3785f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xda1341680d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15a6ad558)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x1422744a81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc6d8623e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc598a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x79072)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xbf57723a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1a233c668cb)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba3544a855)) (.fork (leaf 0x13224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b448831) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be27c4d897) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xce595242)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21c434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x13e2444788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722d44a835) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc4c839) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x12622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xca58d240)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b435865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635469853)) (.fork (leaf 0x1021e43b859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12620c09803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x110a1f)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb255d2b8)) (.fork (leaf 0x17e2ec5583b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x259c55582ed07050c4e09a816a861f22145b788828617044c14d42dd93ba0b72184caa30d3e21ac08b829a860b08945544295852a2aaa181c29d03f508861108aa886033d8c7ac8f6b1ec23dd47b48f7d1ee63dec13842ff91a61c442d7855685fb23440b342f38322131a178c3c5079607ec55742e990720b7e402886885bb0ef421840fd954a03f422c814485a72a9c52a873a85a305c4381863d0c6d0b2e3298166858f2a9432886ba845305d411442c586b20d540b4428b8ce20a2a161c9ed13de051e0a38aa4857729bc51d89db150d0a960048a7513d6292c54542a3955e28dc522829e8543221c5b5888a853f2abc5178b7514550a764c4898b02cd0a6e44b889102d50a5e1df8482851f244c147429584f223fc147c91702d50a2e328898b0c6d0a2655286c516aa1afa143c4b308ed09e655588fb026a23fa13ac2ef05d60582139c2af03dd09c67bf8f8e83cb07946d3426f83ca3692136c1e51b4509ae0f28da084d307946cf419f833e32d2133c19f196509960cf8cb084c7067c6574261833e32b20d2c1a5194d097e0d28ca284a70694650424d834a327a125c1a51939069e0d38c82848f069c6404245834e31fa121c1a718f909060d38c7a847f002c639423d83be308a11cc1df184108c60ef8c1e843f077c60e421d838e305210dc07d17fd086603e8bfc83ab07545f6421783aa2faa0ebc1d717bd07860eb8bdc83532f3c0f081a91781080e0f08bbc84032a842c441ff953a15ba0feca9f052d040e54f8102812f2a7c04b40879536021a0fdca51103e26da0f7c393070507b617c816083d7192c36141e98d9218fc35341e79b7e20846e041e59b3600046ce41d9915a22bc55d4145828a2a920e9ca9f01fe040a0e7cbf517ee02162b68085155506f66028c07012b161c04a8aa6834f31dc0b88c78834b326464d80ff8cae2a9407f8659154d068e66a8cc2833f32a40be8caa811731946318ae11879002e0058c5118c1002e0f2808b03be30940e38c1703b2300c0ea8bf3034a068c0d381bd039e067c0058f8d1f162e0a005c00b1721067e0cf8b9e839f073c5d441bd837a2eda0d3c1a7178d068e0d18bd6834b074c5f2408b83be071c03e81d503ae30e461d8c291846304c60a8c0717fe2fb45ef81e7035206945df8bc117762ebc0458bac83cf2f3c2f68bca83cb077c0e3807d189a313c61e81e3186a308c60a8bfd17ea2b545fb41e3987a309c56f8c2883c307845d5816d175907860d28bae83bf30640b98c1a838f01f40ec8c0080fb077c0f081c7035206945e88bd317962efc5e08bbb175e01f45d641e183ae2f820efc1d517dd07660ec81d703a62f8a0ecc1d517e1075e5ec800317b507565f3816f17d1074e0d181c717a9068e0d381a31789069e0de81a7176906f60e781bd174d073e0e781d31f163e245c041d380162e3a0e7c19f1739071e0d181a91785068e0d381a31765069e0de81a7174906f60de81c71f123e1c5bf41c780162e320dec19f173506a60d181a51761068e0d381a31745069e0d381a91f0e3e145be41a980162e2a0d3c19f173106960d18ba1034a069c7c18f8116f1069e0058b86834b067c5ca41a3834606947c28f8316f506960058b8883472e5c0cfca9f1725002e54d8b8480130024598800a83270024597800a83230024596800a83130024595800a830f0024590800a800f0024581800a800b0014565800682fb0014564800682e70014563800680070014562800680030004561800282e30004560800282df000455f800282db000455e800282d72a8454e8ab682d32a7c54d8ab482cf2a745508ab282c32a6c54f8ab082af002c547800882ab29ac005415394d2002a0a8ca630015053e4fc800a828720d4003413d9066001a09cc831000d04de4178006826b20b400341319056001a097c829000d04b641380068257209400341299046001a093c7f5000504963f9800282471fc400141218fde000a08fc7eb0015046e3368006823319ac00341178cd2001a08ac667000d044e33280068223198c003410f8cc2001a086c65f000d042e32e8006820b196c00341018c6a000a076c633000503a6316800281cf18ac00140e38c52000a070c6270005036e2cf800681b3167400340d78b36001a06ac599000d034e2cb800681a3165400340cf8b26001a066c591000d03262c78006818b163400340c38aa2000a060c54d000502fe2a58002817b152400140a98a8a001a053c543000d029629f8006814714e400340a18a6e001a04fc535000d02762828002811b1404001408b89fa000a03ec4fb000501e600384f7000901d600384f5000901c600384f3000901b600384f1000901ae00384ef000901a600184e90001019e00184e70001019600184e50001018e00184e30001018600184e10001017e26d800880bb134c004405b89a2002202cc4cf001101462658008809f12fc004404d87720022025c26b0011012608d8004808f04540024045821e0012021c10b0009010606d8000807b0194002403780c60012018c061000900be02f8004805b00bc000402b805a0002014c02b0001009e0028029000d00960028025000d008e0028023000d00860028021000d007e002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x168c2ab441988322ab208ac119022a1a7a20cc02d066a0ca419e809500be2a8c01a803b0056007c0068aa908220d1c3de8379044608940e680970136006c0838aaf006a00ac01d8aa3005a00e4208834715521ef41118185154a089412e805d06f2260c0a983af07562a9c015802d006a00ec5518aa9154a10441a387bd044a094412e8223030a000c0b68011001a0e0c20d89dd05ba10b421783cb08aa118452987410e760434329841d14a620e440d888d1382215c14d81550ffe1d7c4608aab072a128420c8ab8883b059c2d185570bb6230c3028aab02d60e542508815157227040c882130831106e015802d070600d401d803915462aa45528411068e1ef4112825d154e09441118185006e00a41838415083611640a480ff14a61cea20dcaa7006a00ec55280370052000c010816d001e00340e98a5302921d0439d8455021a194c0b385a30aae176c4618605155605ac1ca880b1572125c18c4153954e0d1c3dd87b502da00342d482ff0bb6182c0a944198846131a20bcd490601105618382e9100e2aac209c4a1063110464b3895707050c861908379068d0c4e189813910cd102e0e9809b08ce041a203c31b160e0c72180c0991ad6359c6be8d7b1b1636246cc8d9703ca09bc6dd8db71b9e372c6ef8ddd1bda358c6f58dff1af237ec6af8e131b0e383c6ba8e291b2a38946c2826d1c82364c6d98e5504d6371c7348daf1bb639fc6e28de91d2637646fb8ea51bce382c7598df31c423b047038e3d1daa38747288ee91c72399477e8e4d1cf63c3c7308e8f1e3e39dc7518f2b1d163ac479a8ea11d7e3cfc7578ed11d7a3b947668ef91dc23c2c77a8f1b1e0e3ca478b8f331e4e3cf47988f4b1e763d4c7a3830086270354189440582d60a6c41c880110d9100655186c90c721aa21f8c6cb0d9e2aea1f4cf01083a3c0a1f2cf4d09463d3a1d2c9f508550c3643a887f10d50c1e4348b6f10cd02667ae81911ebd022642088d110021ffa043caa50d7a1a0c35d4019806a021404a805f061a2a8c01c803b003e00b4015816d001a0cec1a38aa90f6a1ef43dd837904462abc0ba8185154e025c3ee80990032022404383070b520bfc2ed860b02a50c4632a89b682a720ec4bc83fb02a50c36015802d006a00ec1a58aa2820b0414085869e83470a7451341a194a6195439d419d919e0e9202fc095006a02145518039007600ac0b6800d1306017c4ab883b0b520d1c55485db0f6a1ef43dd83790c16088c1128aaf02ea061455387dd05fe0fec0a9405f930602545518035007600b4015805f0a5e0fc43f083f880bf2ab401b8ced196e00c4631823f034e00ac6138029179206a40eb81d50436087411e8c35006a30f462481cf17f6304411c8c31188a317c6378247192e06940cf8cc100762eec1018bcd03c2085c5fc8c0d046230b46208c5b18da091464a81a31986097c1338cbf19a233ac67f8c5118aa31a41218c9104a6099465e8ccd19d233ec68b81bd1812087c6158c3f18a6319c1208c8d049a098c65d8cc919ca33dc6898d2b19b6337c6798d0f1a4e3504006802d003e00e4551819d00ba2a9404a808507ce37bc01e8e170046374c6f08aa91ab6094412a825d1b1a34b404b8d811a7602646ab80191ad6022426e808715ae0f947a68e99068e1edc3de87bb06f234646b782231ee22abc7a08d211afa06840c2819b1a6e362c6428d051a86354c6cc8c891a1235346b381e5049634746b18d7b04c234cc6bc8d89197235246c38d97198e357c6ca826f19ba35d41368dbd19e236146dc8d071b26374468d826b1bbe34c46da8ded1a8e37346ff8d5d1bba35cc6f58d831bf6364470a82691c5236c46e48ddb1bd237dc7088e251c822a9c7bb8aa51d06260c7548f65012a37840f38a531b8a3d5c39d8dd901fe379c0a48df308b20b3c23084551c1a3bb47018f2f1e6e3884703832906820eac58e8e3d1c3a39b472c8eb51c5a0e0c72b8e391c660e54188830d1cd2394c727805f1c8a36a473f8e651cc206447248dad1d2639ec73b8f5f1cba370c7528e8f1d1639cc6eb8eb31d463a847438de51d823ac41f44153954e2abc52982a5053a1d0455d8153053d0fee44a89d910d50fe62fb8b4b0bf10fc65548085044a1ef41a38967066a0e0a0a8caa7073e1cec0a883ef949e2aea1f6c7110e1e059a180cf5b1ea20c021f4ceaf1d3a37c475f8ebd1d5a381476b8ed31d76386c7758ecf1c623bf47738e471df2396c7888e711d0a3a6c7558eb91d963b8c77a8f0d1e423cac79a8f3f1e923d4c7ad8f631ed63dd47be82711ef63dcc7b48f611eb23d447a28f3d1e663ca478a8f1a87cf3c8c4ee8f2487cb259c19a838287af2c741c143b98b5e17521d6caa9031e0882190c95706410c1e1c083070709038607086a086970cec1a543a5919a059a0a6c14d15490c2e435830b06590e7e553874516c61cf21bccaa90f7a060c111436f93ba0f14216436d81ae044c0b5436b8d762d6435e43659126225455d434f907220141a7886886c32a9c52989ed0e761c441aec70f053a059c40d89b6869f27743ff83cb08590d2e554822506931ef41a3c5d51696174a19dc96712ae0e120cecaa904420674112422995521ef4114433795460cb431e863f02ce05ac420880110d10cb655186a116b21a7a192c401160e100a16ec9dd05ba2ca4216432192c2) (ReplayFast.packedGroup 6 0x2a8c1fd8aa7067a1f64554809506161ed43de87bb044606140a886490536034c245874086170254553833d0fb22a8c19d832d08e62aac235883b10d60c2c1cf8649053603442d485d6892b2abc1bc830b0306124c5578aa70caa1cf452f82e508f9122e5248a4f06c912261838aa30ace1584174880908e605ac0b386c90ce21a92185c0d306150d861b08aa688e70c1c2b38472890f215c44741cd95462aa424387bd0399121e554809515460cb419e852f090e09641fc41cd84520734111448786760c1c4bc846b08ca2aac239c56105d220240b3863902d511ae1c28b190701074e00d802b005a00d401d8aa300ba0d2c19d81d3154e1f64554809506420d1c55787bd044606140d0436f86de2ab21b0c65506c10d2671f8e5486133d342528f4e83a72aa40e683490445074675a81871d6d025e7ac845080372ab4014802d00ba2a9400d8aaf154600e401a8037007600ac001816d03a2025404b837908d6097424083090c0a159c2fe8aab0b52074a184c33b15460dbc24083f9081611c40828aa306de0cec2388115022211cc5538aa306de0c1c2d4883b0bae0c243a280bf01da059c092845907a210aa240c97908f70bdc1c0447385ee0e02238c30702d60a6c404886b155620ec0e9446b80560cf2225c745154d0db61e28478861321ac448836d0611049640d81251379074e176838083a30c845514107822a04144de401b8056006c552825d0679006e556801b005600b401c805d067600a401d8037012a2a8c4bc838105c20bec5558097020e158404d4107805600a401b802d006a00ec01c805d012e0254238409b954e05b4008846f069e0fb200dc01b1559025e5548aa504aa05340e88220803700d40b68003005600a4016803b006e00e402e8aa5012a007c006846b00362a9412a8aa880372a9c04b809b0036041c238841503a603fc0a4845f08c21934329846883a72a9401b802d005200840e98459089d074e552816d001e074c225835c88d702540a680ff08d607441104469867611a4232c0d10ace175c55585a908c90d765538a530e7602fc1ae447195520cec551800d068e0c843de8223030a054c1c082e105f62aac20d846f954e05b40088a530e76194c0b3834f90360d3a236c2e1155511ae5538a5304421c4c39d4469853605ac40a888d107620e41c0816705c2119e2b08aaa88cb0b841c0446382520d044de409981323d8a228c0991ec1101e2038aaa84bb097455444498b52175a20ec6710ca20b4220cc9cd1575105e53a8a8a881f292c5228aba881b3c0420b405d80ba0254015833887c31f543f083ad154d0ece21487e106790d0609b813d10cd0cf6554822515ea0882094c1290256219a19cc42915521f543f08aa702ea088202ec3b300ba2ab219acaa5081e10340a441bd8ace2aac24982850631017e529864d136d017619a833d00ba2abc02f83d108ee2bdc240405f800600e402f8329066a0174557803b005200b4552802b08222a8c1b78307037a106419e833902d6025401b8021003e003c00683e115520de412a825d020a045404b83f901360c3400d810703a60524230834113790f8602e8aaf005200ac04a80370042007c007800d029a0f82205c88110f221aa1f0c3ad08150d0655783dd08ee2bdc2404339955e159c5558493078a12020dec80b10122aac246831880bb00a4016803d06722a94015803500720cd41a08e591b7e0ca419e803719da330c65b803118c608fc0d38c3d184e073c10c821d047a30d46248bc90352075c0ea8bfb182208e46188c4518be31bc1238c97034a067c6608cd500762eec1018bcd03c2085c5fc8c0d046230b46208c5b18da091464a825f04ce32fc6688ceb19fe314462a8c69048632441298265197a33346748cfb1a2e06f4604821f185630fc6298c67048232341268263197633246728cf71a2634ac66d8cdf19e6343c6938d410832025402f8aa31bde385c0b6844908a227644ed89dd05ba3c5476c842d085e0f2c22f845508c20174554825504ba2a9c529864d073e046c4df405d9e5e380c7628eed1ee23ce402e8f771d52104474c8e6d1eaa3d941f38de10046374c0018aa91ab6094412a825d1b1a2a9c6968d8114a634ec6ab846301a2034c2b285670bfa35143a08d19155639142d485c71aa21c4c2508d2107ca3a0c6b88d03063234dc1d58d09050a0f846a68eb51a3a36ac780841c88c72a9c529829b02d6205444689b7138220ec41c865313a2272c1c183ed02ce0eac3a08561155612841ca8ab90426131a228c449005a2a940158039066a10441948419012a017c01d801f001a2aa412a825d012e0fe404d830d0036041c2288459089d11465538aa5007200dc01d8029004205b400781d314a6052423084130c9a0e7c08d89b8882b171c2e585fc88270c1c00184150ac21564555816b1016104a20aca53053a26dc329841502cd113e1de842a889711840a4444980522a9401b802b012a008400f800f001a05340a3845904420744205c40b012d044655186a302221a82221cf4d094e3d3a08ac115154510f640a8137086326e45bb89bc862703541894113822e044c34f4313862605aa082c1051545106620c8095154600d401d802d00560c84557833508222aa41a387bd044608940c281cd0fc20682214c9830a5e0fe20d0c1a1154d107669984168837))) (q (ReplayFast.packedGroup 6 0xb401d80370072008c6e98035007a385c55183e7005610447bb8d2d19da330c65b803118c608fc0d38c27179206a40eb81d50436087411e8c35187a31240e78bfb182208e46188c4518be31bc1238c97034a067c6608cd51776080c5e681e1042e2fe46068231185a310462d8c6d048a325412f8267197e33446758cff00323014604821f185630fc62b8c69048632441298265197a33346748cfb1a2e336c6718cf71a2634ac69f8c5118a6319c1208c8d049a098c65d8cc919be33cc6878d271a76355c2438f571ee2363c6c083071d323aa45528aa71eca37bc6f0816d1dda079c0cd86050af217f42fc87410e7616a42d1830d0816036c3af80ff0ca63a0c1c1829d1e5e39bc6a1814902ce3b144e08d4905d2048c4038aab1c8a243c76c8da9155a110c1ca8e5908aa2ae478a84231e020c020cdc1cd03a2079c7768f57007600e4015802d08220c1c74c8f771eca2a8c1f38def007a385c0118dd3000637840b6800d02d60a6c00d8129068204d4405880910d639bc76c8da91556391441d833907ca12847418f1513de1144797843d13820c64329898d053a02140cd8ec30afe106c6a1819d1a921252189cd5b15520f9c70b8313082e2a92189caa714a635c46968ced196e08fc0d38c27179206a40eb81d50436087411e8c35187a31240e78bfb182208e46188c4518be31bc1238c97034a067c6608cd51776080c5e681e1042e2fe46068231185a310462d8c6d048a325412f8267197e33446758cff18ae31a41218c9104a6099465e8ccd19d233ec68b8cdb19c633dc6898d2b1a7e000c58e8c510822314c1a3830718ce0904646824d04c632ec6648cdf19e6343c6938d3b1aae0c4c06280bd02d60a740948341100211ca189c1cd03a2000c4c18b1d08220c4c7378085060e3a641d88f77075e380c1d58aa714a63d5c0f38eed1b023aa45528d2d1eca37bc0118dd31bc20fe4186840b1e5e0d7420980ff0ca60cac0a681491cb209446c684510ace034c2b2855903fe2aac7228d450e82346414e81670b52110c1ab8d510e26348476289c1100e3a0c1c18d031a6e3b646d483951a1235347b78ab91a3a115420f8d331e26103219ac4b1154a129c5568335085512d6737830089632a9c529864d0e761d0c2bf811b0945129e22c8aac894b2a940a68aed028d128e529829d093326ec5b589be892b3964180448794a62a9a239c2cb13751146183816b053620244358aab10760d5c1c18aad072a115455c441786721164556411382262a8a070c0e901c110065538aa3020a044c3a143df8fbe105a19cc33915590ece2f185ed0bad0ce62158b25085d08a65568457089d08062158aac83ff031406885fc839b3cdc0c48f38838b00ac55183e3039a006401c803b005a05b41148aa3000614bc4c181c513ba2ab421789f5059e0c3c40a881b03fe03141ef41ff82d607fc05e83de83ff059c3388400838b2aa40428aa3065a2c742088489060e2aac19c80750c7e19041d980bd050a0cf40ba84a103fe0c640da857106560714275858b04010ce619c832284532a8c0158aa908a21ef40ee822888a300ac01a803b005a0d1c58e841087c71ef411481dd15510f7e21483ad8fc20cf219cc0c506710c8e4c1852f13da0b72185c0c501a2180a16ec16b102a0ebc18741dd95f2088a0edc6c9020a1af20e9c2dd155907360158aa51552095419e4151955209541d6405d9cda0d6c737401b9e023c0c4e889d302d500660e9802b006a00ec04a801b00ba2a8c01c8003005a05b40a881d3003601745518039007600d4001802d005605b40e6836f03a2006c015802900620174297802d00722a8c0b68003006a00ec0e981cd155a0b740f389dd085e27d4797842d07963b147768ed91e2a276c7b889d91e7200dc6768cc3196e318c11f81a7184e2f240d481d703aa086c10e823d186a30f462481cf17f6304411c8c31188a317c6378247192e06940cf8cc119aa2eec1018bcd03c2085c5fc8c0d046230b46208c5b18da091464a825f04ce32fc6688ceb19fe02546038c09043e30ac61f8c5718d2090c648825304ca32f46668ce919f6345c19d8e991d4e00647b283e71bde00f470b80231ba637845578f411552356c0ed801b00560174297802d00722a8c0b68003006a00ec0e981cd155a277421789f5085a0f2c008856b0abe1074555816708d620e4468881b0ffe25e424341db9a320cf40ba83091a52076c0ee81c104aa095c12782591a06088c62883f91eaa34bc6a18cd91eee36346c08d110f7a314c4be89791a7e338c6928d7118ce3964741838108d6355467b8d3b04820bec1918e431ad634346a88c8d1c5e39b46be8d211ace09346c58d371af6098c6cc8d4d1b1232ec0f28d631b2e33246bc826f19be361c6de8cf31b2a373c684826d1bbe34746dc8ded1a66372c6ff8d491bba357c6f58d751bf6361470a8d931c5209ac71f8db51caa371c7348ddb1cfe37a47498df71d4a38447598e251d8238ec76a8e511dd2399477e8e7b1d1e3a8c7588ebf1da23b9477c8f111e3e3cac79a8f3f1e923d4c7ad80991ed63dd47be82711ef63dcc7b484511eb23d447a28f3d1e663ca478d8f0b1e020f7c1f181b482a32a9c0a8836f155a2abc16e87d506c10546553809506762a8c554833d0fb21224555846b1076125419d8489155611ac41d886b1126) (q (ReplayFast.packedGroup 6 0x10545524155954e1934529815509450c4e5538aa5154608940828113082e0e7c12e84a4844b1ef455482250fba0c4a20bcaa714a6193408981150e7e1c442514415894e0ce2208c5e70bde176a1f7caa51552095419e4309954a00ac018802d006a00e419d8aa30076000c0b68309154e0c043de8aa9044a1f741f78307062615fc062816b068220040b3841706450fbe0168aa5082e00ec01c802b005a00d4018833b060e000c5518309154e05b41f7857f0af205ac1a088010596128a1f7c02b005a000c01a803b00722a8c0188309154e0c0455487bd04461c4c11287dd02a50f9e2bc87408647194c25143138b96171c20a8b3b0c01054e0158031005a00d401c833b154600ec0068aad02a60e0423582fb1556106c237430987c60c0619d8347060e050c2358465155620240b5403180622abc5548aad091e060c1e2847f163e11e216ec903155508764f8833883ff207c4f6830e8337066c5564125824a27bc19c41c5954e161452e819995522a9c39e873f04ba0664110419b87a211641004143907616a443585d70c0a0a6a018caa3007200ec016802b02da07145538031028607fc0e9819b03a61f544c1852f155a0ebc58e8429082215fc183816702420c3c1de83a483ff2a9c3ea89830a5e12c44f683af03fe0fb210dcaa70faa15fc38881a083ff206c187419b95461b2433886390d4905565538aa3022a046c3de874315521c4c1114143806207140018aa70faa10a42bc8322818329241f7405981ae034c2e9403d84462aa2018c1c5154e2a8c016816d154a066c4ee81d3155a10b421784610796294c018864d137e26dc08d881b087900c6552802b0062097419e403182da000c0e28aa7005a2a8c0cd81d3155a27742178aa508c210b41e5845f14a600ac0148031006a00644c184131a5a00dc6768cc3196e318c11f81a7184e2f240d481d703aa086c10e823d186a30f462481cf17f6304411c8c31188a317c6378247192e06940cf8cc119aa00ec5dd8203179a078410b8bf9181a08c46168c4118b631b41228c9504be099c65f8cd119d633fc6028c09043e30ac61f8c5718d2090c648825304ca32f46668ce919f6345c66d8ce319ee344c6958d3f18a2314c6338241191a09341318cbb1992337c6798d0f1a4e34ec6ab83ab163a016422a80c10f6e1ef434d8aa91a32088c1128c871a4206141288c891a6e34141258d531a12098468e8cb91a66331c6a78cdd007a33c46a58d071a3634c201ec03515462aa401587bd0446061401c83091ade1ed46c78d5b005a104474c8aa703a6294c7ab8aad13ba10b41e58eed1db23c544ed8f7106de3d941f38def007a385c0118dd30076000c6f0816d0e7610543a0865302a63a0c1c18155039a07446c08ea91c063ddc7628f2f03ce05b4008800d133a050c0e681d11d52380c7bb8ec51e5e20e4446829b10ae036c6d587ff1cde23344608e5915563914180839506563c020a1c1670b46106c2fe819d1186181472c8e4502d6006c09b81431b5612d20aac9c1102a206c0b581670c0a168c2fe40c1805600b401a8003038a2a9c551819b155a27742178aa508c2260c58e84110756016401d80c10af20ecc16e40c1839a0744001803500762a8c015802d0072104455689dd085a0f2c2178aa508c2117c4ed81d3068e356c5548d711b0234b401b8ced198632dc0188c63047e069c6138029179206a40eb81d50436087411e8c35187a31240e78bfb182208e46188c4518be31bc1238c97034a067c6608cd51776080c5e681e1042e2fe46068231185a310462d8c6d048a325412f8267197e33446758cff00323014604821f185630fc62b8c69048632441298265197a33346748cfb1a2e336c6718cf71a2634ac69f8c5118a6319c1208c8d049a098c65d8cc919be33cc6878d271a76355c74c8ea9154e294c7ab8e031eee3b1479781e708aa3bb476c8f151ee20dbc7b283e71bde00f470b80231ba637840b6801106ba03fc0a682511b1a030437c871307da1cbc68c8d03044620e440d8d45061234846848235111a27046a88d371a3a2ae414d88571a9a34cc211856703fe03546d587ff1a923c0472285a91cde2334741849481832a9c1ae865314a61d04069816b0536205444689c1107620e40aa838302ce168c2af8561018217f45558a2b0c1212841ca8a411572290c1098312887b0fb4258842b968a1cfa209c5790afe05ac14d8815111a10364db883905950cae2118ab8862713b43b8876e8337071401b802b005200d401d8aa5005a05b40cd831304ba0cf2189caa915460c4c3de8223030a0cd2189cb1d08222a9c1a3810502260e7c05e8115020a128c55284a70671066e0158aa50336097419e419b838a34b401b8ced198632dc0188c630056309c0148bc90352075c0ea821b043a08f461a8035187a31240e78bfb182208e46188c4518be31bc123803b1776080c5e681e1042e2fe46068231185a310462d8c6d048a325412f8267197e334400c8c051812087c6158c3f18ae31a41218c9104a6099465e8ccd19d233ec66d8ce319ee344c0b68039154a2aa44c1802d007a0ebc6288c5318ce0904646824d04c632ec6648cdf19e6343c6938d3b07622c741d58e031ab62a8c18987b50f6e1ef43dd8d191ade088c1128d21030a094469b8d051aa6342468e8d331a9e105c0e681d10052) (ReplayFast.packedGroup 6 0x864005807d038e077c6398c7503c608fc6148c650b8a2fda11fcbfd182a08fc6148c650bc2301a11fcc23181e308461b8c4918a2317210cc219186208fc0458c44847308fc04582391892317c0058c74882732dc660424799aa330a118ccb7197d0756123823103ae317c0ea8239189508c663881d718a231620ebc1d5188e31140f181a9185907560d48219186506a61188413082a07540eb8411035110560e78bfa88270f746054411979214c45e540079b1a001c6c7440f9ba600146ea440d9bc220fc6f143ef9d4e260c75443e59e4604047924035806a3d3c2488f4c806b00d455743e19ede064c7b8423d9eee00247bc4239843230dc11e83dd038e304a10cc23907c2073c10c43e187ba303a1efcd43042635121eecc05012a301a1e8cc6318ca188430d816a873f01ec03742379ade08dc6b8434f82e605a219dc9570a3221044344321851a0adc13b43138a261aa2185c64b0d810c06404887085ff1d343a5829a85fb0004155827d04ed0b362b2872c85873c0420f8f028533169428685088517168c2d2816684bb2a9c2bc85f901ae1d02054caa50d7e042c054816a819f033c06c85f882172a9405f810b0d7d07f67368e6f00ba24dc55541ed955e289c5b88a2e838b0bd40f6419b88fa2aba0ccc6a3154505562fd80c902a7181c0b5415182ee05e40b040b1815a02c40b0414987b60f640b04143915622c40b540c98bf603242fb412591f62aaa088c48d078a120a084c1f502d1041e499893902d5040e0da8ad1037104062228aac817f1aec55240bd955a10cc589842c813725a44bb8aba810f0f2c216405991a60bf201dc84102cd00e6553821b0caa294c14e89b6806f3d5425d8f56806b3d347a783e5147e2aaa018c929124605aa016c4a1062d00ae575814880531d7455d4021938a272c55d401d80b20e7c06280c90ba500665518039006a00ec001802d005605b40188087155e0dbc1908019155e0cec2448aab1552124c0c18aad078a0bb423c4019805a021c5578aa503362a94015802d006a00ec01c8aa3005200640188087155e0c841bc836f067600dc0018023004205b4008800f0136041408a80bd13de0b0c5b5814904022ab4575810307ba2a9c08489bb05ee007452f8a5d07020a641a2883b03fa21ec43540bd95462abc1b783790642026c082833b060e0454092811309022a9405e8aaf02a102f655381c505ee0e042d485d7017a09745a285e9028e066452f8345059a208418740bd954e044c08280bd154e044407681010802041c52f8821068902f60b380bf017a1d1204dc33b028611c423585671555021e015802900622a8c01c8035006e00ec001802d02da021c1b783790642026c1f081550a5e054c5568aa707a20c0432483a50d92066c35e4223822a10c20aac02b005200c4043816d005a000c01a803b006e00e4551836f06f20c8404d83e102a60c0410d815481372a9418083ef01361294189825d017a105204dc30107de041420b8115154e02f42514087805a026c1458aad010e0ef41d24087805a0a2c551809b155a14bc1a78aa70faa021c36486490d7a116419c4087805600c404d802d051614bc01c8aa303a60d3c55387d5006a0cec01d800302da0c0404384890b8e2aac235897910760c2c1ae4087869e2a9c01a8aa3005600b4001803b007200c414581d306022aa43de82230e260cec04d8aad02da003417f844f060e14bc3ea845908ae021c327816710720ba40908aab110625e423543ad8c0a0c2c2ed435d853621aa17fc5a30afe155c17f88d507010a2e04d89ed02da0d3c04d821b053a2a9c32a8a530faa2a8c001800f136e26fc0978361103615e40b383ed02d618e4145434f82a6026a1a5c97b07bd0c266798d08844b350c0fc8d4482a700d401d802b006200b401c833b15460f8c1a3800302da14bc0a981d309122aac554833d08d609543f081430d92041435e89f50671054e015852f154627b40a986c90c96103c35e87e10679054e5518039005600b40018035007600c40a98aad13ba10b41e589db13b227b429783e3081e08940ed83ac844b27b401a803b005600c4016803906760d1c001816d044a20ec41c846b08ce059a112c309044a175a184c605066a05ac14d881510de04dc4e04225805600c4016803906762a8c01d816d002216a42d1838108d6059c17d834f1555076e33882c682a727b42978aa307c62aa419e82550fc2076c180409b80562a8c016816d061227740e98aad085a10bc1e589ef08522a9c529809b0c9a26dc4df881b023610f204dc02d15460c240e9816d0056000c2148aa714a62a9455689dd085e117c4f7842d0796054c04d80c5017a104c0b5829b1676205420688888137026c12e833c81372a9c0168031005600d401c833b154600ec001816d044a0d74329846912f20e0423582fb1556158404d4153805a2a8c18481d302da00ac0018035007600c42148aa714a62a9455689dd085e117c4f7842d07960cec0a984110825054e015802d006a00ec0188429154a2a8c1a5825d154e0cec55483470f7a088c389815288532a94207caa904aa0cf219ac6090c16103a184c037005600a401d816d005a0c241f78aa7066a0c4c05e8b4508290cd601d802b005a00d4018833b006e00a40b6830907de2a9c551834b068e1f743de8aa904461c4c19a441582aa)))) (q (q (ReplayFast.packedGroup 6 0x3592277c2611a6513b668e8d3289d7347469c424b84963422274ccc919c907360e68cde89cf332466f443d88363c142818eee88370fbc2818ef287df0fbc20d85011d950fbe1f78ede8837103c13584ff1d3d103e1f284fd1d110f961f084fb1ce90f8612684f91cbd093612684f71c95093610b84f51c69085e0f3843d1c3d079e003840f1c11001e0f38217049a001c6d841e783ce37d210bc3e1042e13cc6bb43e1864613c46b0432384ce13bc6a5426784c213b469a426184c213ac68f4261849613a4685424b8482139c67a4241839a098467041cd839a0904665416f919e157c0b787050b02106a032c06500c20c8a0d4c1a904cd07860d48c5503c20f9463541cd8352092c1f08c56806b073401a451f839a147a284c5090a3d157677f8f108ab73bf478845579dfe3c3a2aacefd1e1d154e76a8eea8aa33b54774454f9d2609ba2a6ce6b1d01152e7348e808a9339ac73f45479cd239fa2a2ce3f1cad150e7098e288a833854714453f9c2a38aa29ec2651bfd07966b581e48a7735b40f245399a82355229bcd3f1aa914d66a08d568a673454694400b80163402133cc55049506a613381a9185d099e6158c42847b3d9c11e425f9eca08f2118cf671ed5080e7b28f6a83ab0754674400b83aa002c67541d7840633320eac5330462099c12f81d703aa3252299c20319a514861018cce847b3da411e40999eb6026201acf4b0069147e7a4803488cb3d1c232451d9e8a11920e6cf210399142678f81cc88233c7420845079e3610421eecf1907b9141678b83dc8a073b6c1f7c5011d8d09be752826e84db3a8c13641d19d4207441f78eae83a3074475e450189fe140474d83ef1d5514060e88eb889ff3a1427ece7109f7396c27cce4709ef38c427ace1b087b3814207c1e71be109966dd826484c736dc13142539b66094a206cdaf0499079e003840d081e36b40f38dc2881f103c6eb440d881a37920f2cd7d03c9090e6bd8242843f35e410f42699aea085a003c4f304d2001c6b9843d1b05001e0038d9089e73574278cd4709df34c4276cd1b09d7341c274ccf109cf3374130c241198d092e63481e084830f94273826104963224633824089cf32dc65c43e598a60f866158c3e839f2eec0e742719772073a11ec271047a0f847ba423d847a3df2138c27107ca0f847b943e5847a3dea0e6c1cd1e6a0f9479541cd839a3cfa208c4111e660f947944411839a3cf21eec3dd1e620f9479343dd839a3cea137c26f07de3aca137c1d11d8109b613683ef1d6109b60e88ebe84d709ac1f78eac84d7074475d426584ca09ac0f38dce84d7103c6ef4265881a37b2131c26304ca079c6e54265881e3772131c40d1bd5094e129826303ce371a131c40f1bb5094e2068de8849b093412981e71b89094e2078dd8849b10346f341e583ca093421e8d8a849b001c6cc424384de090c21e8d888487001c6cb421f84da087c21e8d86843f001c6ca421784d6085c21e8d84842f001c6c94203840609940eb8c8f04a5080e65b8cbc83c30784131824d0486322a0f0ccb71975073e10f83dd039e085c0f082030821139679689ef1e5d047e55287c70bf6047c35e41bd810a06f206ec17101ee037220ace6d1cde07f420a44e38002211440d87fe86172a94364830a80df05bc03b806e89c3260c49d838686430004190431395461b34189429982da0a6226fc16f012601ba1a5c17101f20372004c0090695076e0ed8aa48903260c24040898002022226ac16f08350bc61de82f083d307a455143b588b600241da84d4899b175c5a085dc888f0e640c98447099903860708aa2883b262c20e40ab82e602aa23fc47f155d11de23b8aae89bb1d0c55344db8e7e2a9a26cc741154d135e39e8aa689a71b0c55244d18d522a8a18bc3171555133e00087fe8313062450244cb832229b2264c005106d131e0c984cc898b23f455542a592ee0a9213bc00104ed130e47f8aaa8983000c2a344bf830e261a25ec17101b90c5618a8aaa86330c64555431b86362aaa18fc31f15550eee0c383ba863b0c7455544b982fa19ba25ac16f00dd00ce0b68032823b05f408e443388662ab2216c42d155910be2178aac894f05c431b44a5886a2ab224ac6a1154512460c98a86891328ac557448780122a2a23eca27155d11e65188aae88e711e45574227844e2aa2238c16f0aad0af600484d4848b147455141d7848a075c6368c630c1a31920ebcc5103ad0ade15b82bd02c111be377828e88d333b43688cee88cf0f240b0428982da20f4296850883d72a9436481ea82172a94144810b0d9a05aa208c4111799075e0eb8c58806b00d47a94465806a3d420e7c1cf17f10f761ee8c0888c31af45524451816e06041cf41bb836e2ba40dd439f82de0bbc1cf444f9a861d446a244459cda246473744439a861d5c6a2443d9b02077c6bf44299aa2354c6a18d451a6e2bfc69744179c2e226470c4415925e2aea209c09501260c0639d8aa685b70e0456e838885a72aac1708393063d096614d830102d5052e0a58aa4848f28ec51b8aba847f0b841c34239870e2c341c04219850612841fe41e3954e161416941df955209643ee8aa6838f065c0ca8160817f2a9432a80be834f05b428441a5954e19343a5873e833f0d5c1a98ab880fb385c16d8e188017091c209819f034a075464b81a70472) (q (ReplayFast.packedGroup 6 0xf2340caa714a6195426e467f95560e5c203467d98ca1834631467b984e16ac61446579556391402e86568cf32aa412a8226892b1edc24a4677839e09c41208309049611a466d4673885a2ca4217466f92e62532336c4d716be0c02335c839107a059a320c0b5046600f2313c2af07360f5e1eb8384801709c466186410015146e5568ec307963b12138cc8501de321a0e7c1cf0a3609c2311c6230c4e2aaa323ce9912ce3a5a320c1d703a918c62dc857f08e1163e2de85290b1d015605a85de8033015400c803287430e841d38ab885970eac1c5425d954e15e412e83010a560b2a314c8011022133a149c293137d18961cb838a8c2316e42de8166813f17f404f85f68c1f181c28a85b1167e175a301c6090c162aea2fcc56b02490b765a082dc8beb02142b584068b1305ac292815489ab18142bc85fc80a700640298032895315fc26a44858f6e14641a3413190d604c443443f98a4a0ea62c283f886d70dac55243a5954a1b243258460821b04342304293825e26da060caa9016a0304119803c846f12a42428482819f18443078aba81832aa40ba8aad1552030415f82c10c5903065548aa30c5234b430180cf155202d41c18397155628f468c8d050c82191c16d8c51184e022c29081d5198613a467e8d111a4a34ec4c1839b155a18541d48aa30526002c29981831e8208dc76c8623082e18947218def073a0ec41d580c11dda2a9c3368e0309ca3c547618e831c5e356c3188e590ba2130c2bc8537034207945528cdb0a7a080422a84e70a860cf467c8d51069209446868d67157234841218d3704c635346fd8d631c1e087c71282531c7637dc7058e211c6e162478084231e050306556861515522a8c0608629057e0b0431640c18c06033c5518aad1552030415f82c10c5903065538aad016a0b6c1c185bb0402260c1cd8397154a27bc555852f0bea074c1d48a39074a225444982590af209742fc860f018118a605a86290705185615c83af05b5033e5568aa9019e0afc160862c8ba30a6c30a45899ca639942e843e78cd62a9a067caa70c062aa405a82db0706260c1d7839b072e2aac1d48aa30c520a4c0678aa7155a08042c48a5301b60f9a067caa513da033a149caa7155a19bc55685bb040210b425889ef13ba05b429585110c5a21a440682928cdf2a9429783a48cdb294c7ab43a5954a19241d2466b94a61672314c39715560e6c268842c8c27184c43844d1912e18a216bc2d702d107a655186c90c7e07a459b84d08cd310e455c46679552095411046658d9205aa331c17102cd198677d855d0b9a197e7858f0d07d23bb477a465d9006133a0b2cced02ca33ba32dcd430eb6351232cc46919b6139a226c44d0936131a32bce4d03c3398473b41a9954e0a6c17f83e6811706a404581e08c8f09c412281ce8c8b37dc705464399da1b9c677407f955601fc1ac840686d339b41b48e6e8c83321c0778c8482332a9432589bf0232134a31dcee11de918e6101825e8c6f33b436f8cee8c6b3464690412d891e120a067c983025a15e429780cf0bf1130e6a1875f1a8904b6555829b02d604b444641079cda041c73740db81b6034c26140cf81a2033a319c805099d18c63018aa9016a2ab43188aad15520e5c555817f0302158c16d8983154e29543108585051e207c487463187060afc160862c8c5f062c0c681608c5b05fc0c081608c57149444346298a2e27742df46279b520a146d546259d2e0ea474c46239b5220346d5462194aa16140f1810d09b1186e4c18525054117462a682bb0a9e3a3c2a8826d0ba1179e3a485e68c072abc301848f08e518560b582591012184e59b886e8c072abc0c18aa88beb260c2978886825b202409682dc819f033c26143a5954a1b241d284608b3b2a9c3a5859c8be714ac15045eb82d60a3c2f4c813121d179e3a78aba8bcb399473d45e3955a0ae42d145e1853605ac409888c8bbf0e5c1c145d18aaa3b442e68ee50b9f3be478545cd8a12141c04c851d0406025c12f40a38146029c2fc45cb8e9a05aa2e4c25b1571171e1c38b1107051716338867502cd170e6908d368b83225c2938887074a2ab22dfc86b16ce21b22ddcaad08b208020ffc52f03fd16de05a8397070d16d608d810f09b9029643480a510e116c628a86070bb516b65578183092611ca2d1c5a3155916062c084708b4f258428c856b0f6e17522d1c45f0401168655386550b0a2974180457d8afa2a9a057c0af016605822cfc9ef08be220a2cec64d09b9166e555828106aa0c7a2ccc9ef08ae220a281c29b0eb2140a2cbc5790c0a180a2cac50f034d164e04a85f68b23095411540a99106221c09580a8852709dc19082931105163e28881a68b1b0f0c1e0816081af033406b85fc8b17159c30285d88b1327bc22f858782d60a6c40a888c8b071104216457d8af21d342258b5709b115d60ac815f0589051e0c580dc80572a94015814688cf0f1c233427b84f609da2b9c27f04ed15c607b84bc8adf020c18b456d8882021a2b4c03f00650ea61d489631555158e15f82c102c1140e1b2875305350aee73d8e7d00ba39847218e4c832725540c987b90575140676e8ef084d73b2474e826a89ff39cc74344fd9c92398a27dce491cb913e670e8e3289ef001c70344f59be6381a206cdf31c1909a6134840c89e735246af44f19a92) (ReplayFast.packedGroup 6 0x1a7c10f42658d3e0992134c69f04d1090e34f82428a771a7c29d41e58d3e07920f3c69f03cd13de34f84f6842f1a7c10b447996c211e2371c5a90dc51d862d4895712991a9e35381688cc3103c3308ed91dc11d7e5548255044102a64bc80a88eb30e4c170838a8eaf040409887538a322a8a3a8c667154d1d1e15085250b0d1d164b085190ba91d0e5578a3d116e12223a0c2b908be0ce231acd510852113c31a473f8966194c55346bb860a077435d473d8536096428b85be814b035447188dd01491cee24784af05ee060c24141b3894206ca1e5c3cb15591ce6554867915b6199a377cced0dde33ba39bce17114a3862382c2251a9910262048eec85af3c2476c850081db3c0478189d301d901f670b8e1900fa0b5a14ac29515551b2e002816a852b1b2c14a470383ee07c455c461d8e061c140b341439c2e050c70c40fd954a095407e458b87a62ccc2c546178c2e187400d469f9ae21a446b741d58d3e07543998ce283ab075467d473399da33bc66d8af119b1137e71782fb1c5903b678084df1e05030e06180ed02cd1cc60ef833c8e5f161404f472d929220fc1c1472b838e0f3c25e46d785c20ebc36b41dd9552077418246d7854e1b5a393ca5f095e26da392caa714a61be42ce85cb09b902fe552852f017d16460ba85908e47077c12a84d88e4339dc73c84451cb213ea38fcaa9046602c401e470182a61aca36ccaa9046602d401e46d787260e2205fcaa50faa02fa313c0b50c4d0f4e2b386050bb50ea61e983d50d61058e4be83a882b7056c0b182c48a73350c1068d44863b2aac18e8ad7063d11ce557848f08e514d629c85351a86351469d8d2f15fe34b22a9c95111762532068c5d701a217522a8caa513da076a1a5c0e50695153e2a7855284df09bc2a9425384de154210fc21f04a51a7e0ea8cfc8aa71a7c2a9440f8d3e3b9a135c1d11ce63a32132c26b0c46073c138840e84c7098c31182651c011b061318dfc8d43098c6fd41d183a21a82136ce9104d91ac605b87008d231ef455142b7856e058423386d68ceb08cc05a85908adf2aac250856e8113262440b80888b1f19d42c7415580da0552310c8390d21186e3108aa68ad30ebc30d43c1856615a2148c3c1052215ca2c1caad055e160a21ac9ef08690ab615683d30d610a6629482988b03232c2c042898a220a2226fc4270d810c861e382e304fe0c82226c6d9155106360c680b705f2137a1d1c3a3089913a629084e88cdb19b4553471d94a211e238dcaa30a320cb4080846701791c66229845b0e111c5e05c83828e2b14544374713829209da386c44108591c2e747826c8e1308d41168ab88e0f146443447018172058237fc8b7155d1bf6149816a879f0f341e781608df702dc25a46f38a9e1542378ce770ddb1a8474581d08dd7176459985da8ccb1b34332446f99da33bc321846e89ff385c58a8e1888ff13fc135403b908600ea239caaf08e62c7c23f46e992f214bc44346e592f217da371c97912a62532370caa71a5a113c69b8d4c892b2a8c28c84948bf302dc2b141f3947a17e2084c1f30211124e176849309051b7e55480b50d05110e6a18d4508861d8455d403f801a0acc01f850c8cd310fc33444299aa610a46968d368db70b9425981108db3089c56d82208daf0a3417185728a5b1edc369450d82c202c401941a78a5a19d428681a68dab196c261816a851319d414446d392ae14642eb42998cea0a62195cf011e060b0c19546c1884a05a44e886c08da31a7c77246cf960a0c6a365c56702d51b26555831f15a60c62363c9c116aa26ea362c00306c605a2361c0e503651b06001816a8d7f207426746bd81ca0ff235dc1df09b904e620b8e20814b21c4052813902d516062dc8580850f2abc0c782868d6f25844b38aab05c20e2235ac2e1016a0ebc31241538c0a054a359c5fb168a17fa358c2e3052209ea1b6caaf091a0db2357c44104311ab65578a5303451aae628808a8d5309d42ef431595560c5458b83168d4f05f40b546a592ba259455d44c5850a19ac26742dd95560b74262466189ca19822e6c4e50b99106e323851b039e188c138841a8a9f191c2a7426b8a36191c135450589ca14121f7c2710a36191c0e7862307de3bda0e8c64703a11486138852084d3188c134400784e2188c0e780071c19094e3118252864709c40e783231ac9098e31182628a7b188c29e41d784e2075a0eac27103a909360e7862304e2093472e41e784e2188c0e781e689ef073c138862309ed13be13881cf09dd099e13881cf04cd0f860e7862304e20f8210bc1cf04e2188c10b8e32839b073c13881cc8d47073c13883231abd092e13881cf0495090613881cf0481022e13881cf0115098613881cf04c234e2299c00b0a6514262728508806b139401a451f89ca147a208c4e50821141e27285068aa7146c2a945518a361542136c64704d909be3238e9504dd1a8628d8ecc8d3f146c768449192ca1242142c80d050a2aaa07dc0fb09791a76555828307260b8418b469b95522ab422082af007a10b405b80b908cd049655581670d1e20140924699844a35420aac0710a46055234bc3af07011a564f782008d23206c319468f9182230c0b3468d88b203e40a2468b95560b8416284068bf3254c2fc46878a5e27b444146859a8608446a2423f872e08fa341caa90466))) (q (ReplayFast.packedGroup 6 0x1c9e2938888869b2a9c25d872710420c0404a834c8b971954149425f94a2172a101c20304bd1b8637087a88f2f022c27347819c1e1dc67128740847b14bc3ea816281333b8c77a8f0d0a0e00d404c823d0f5a14141f48f068ed737bc35b44739a32348427584728e57399c73d448794b6121a35bc40d082e1f1a04bcf07012d0f7e68c82670f061e4413442099a8635141ef820888f70ebc23d4623802e004c395454592ae1ada29dc83d0b4a188a1a5c3c302fe0d2a01fc011001e00fa131c53b04c507960f282628a7b14ec29e423183ca14f204cc0990461080e04c8202811f023c2a24757811e394a3a0c08f1ca107560ea8796848735a412146fb99f21bea25dca5f09762a9a39dc2a70ed51a363c08aac8c3b1874557417b82f61dc21dfc3bf0e7519d622087568bb31d0455644c580ce01a426245cd82ea19d2272c55f0b990b8e3468aa485230b8c148432386461762061c4e50cad027604e80c28d4739347338e7b09fa1eca33bc6771e0509a635182688157020405547a78f4e3c02382cd4d09e10c8e3eb870482ab01c40aa421f8646087a3f2c30909d5187630e87428fc7141c28284de8fc31b447708ef91dea3c2c78387dd8a0e025a0f0c1e104d91e6671187988faf1f5c6a645db82a60a2c2ed46399dc2141c77a80351e0e026431c446585361ba204bc0350a0a02642328231012e08f23ecc809112221ba0d2c57d0b3a05aa0becb45034901f60be807c8faf113c69744f389e609a21a7cf011e06006c2138425069d1f4e4108726825f205409789c083372abc0c7819a8e6f103c77c44f38f6213ca28ece171c321cdc28e47d190361a1a359c5250d651f3e4e38602827304e43cc47cd9c161f1a239c5d9044a35321b3caaf077e05021afce6d1cde0d7c1b38ab8828311cc557413d99b6050466c412f827a04ba3e5cd6704851f2667b86fa8ee707143b947c79c421e623e0caaf14a60fb40f647bf927203b234fc9610d3d1e9e3d38f028f671c2c73b87b287bb39ec379870b07b91ef61848d228f7302141a347b38dda00da3d8c30909d91a9e7368e6f06d21a9a3d7c64d13a6126203ac57900e918e631c85050f5b119404b47ab81261142353c9390d4d083671087991c99001610680050da917666918d2d0dc234dc2ec47a99ac6087a37ecc3d18a219f427745cf851a09da08cc1190df90f762aa86d10b9e0f723d3c425084e05a23d2c82106891a7e14d869e89cb393c730872109ca39da3d1c64d13a626e23d0c4f909f51af624786bc8def0e7426344f989ea13e235fc8050d7d030617b80c08deb1bd437b81668ecb0eac3b2404b8442012c01e4551954a14bc2a8479f8d621e7607284bc8f37144c30384cc8cbb204432e47958c9e129a085c1eb154a05ac291810a8e8f254c2ea4589955205d433c44df806a119426f43639cda0d8c737448792fe121a26ac4d50b111b167368e6f06d21b1408344a98ac212a2300c4bd037e06e2097c12f0c8d01d603c807502a6180459d84d4841b350c1068d4482ab054c0aa8523168e180234fc5bf0a2a09620b9c17302d509ce1708272821b045c0864699838a0e0234bc2fb11761a5a06dc27901b605aa33dc79502d513de27b84f88cef27244e78aba8a1f16cc28785d48cc30a6c3a3464791122cec44646238a5616522e6c6f70951147644f816a8a37094418244e580ba390a26fc099012e18e216bceed1dea0b5a21ec51d012d00de01b866083a3137c34c867b03a1099626f867b0d32099220dc6990cf619da1eec0370b9909c634c867b09be1a7c20d41cf89be1a6433d869f09ca09c428d86470c46073c21e83dc87df137c34c867b0d3e0fba27cc4df09f1001e34c867b0d3e001a191c67b0d320c8a2a2c4df0a890d2626f8348849b137c33d86990d3e093227bc67b0d3213da277c67b0d3213ba133c67b0d32099a1f0c4df0d3219ec34f83e0839b19ec0e646a38cf61a64351424b8cf61a6412542418cf60902045c67b01150c2634c830884c31a6433d82608a671a64299400b8d32002c68a8d2a813300dc04c4097806e025a3ccc4df1c6d1e5e34c8d108df71a64686408f89be38ea039c08f00e61bea3cac8150b0e2cec444479392fa14ac44145cb903e270210bc74b0b9503ce07984bc83cf1a6426f867b03ce13e427f82168f23089469645d99a9e346427645758d3219ec661824a8413082455c44f189e2087a1dbc0e503650af61db82bc89ff13fc7014037806e3d5452f8f56806f00dc55344299a7a10a20adc57502b6067a108c5d9166a1772106c211041a05a2239c18308e51a6668181851a0911de5538d2f1a761a620c2c18515510e6e05a839b07050db655782ed06d9066e557819b08ed1e3e22d87028ee312cc3b8478d8da23be23c5c845108e059a3c4c2c506311e1e30187858f6a1b4a3c1c4f304d1069e2d98847034d1e06233842c8eff13ec23f477d955a0f142c1477b81ca03723bcc95712ce0e223bbc67b18a219f412046ab8cf61aaa382cd231a6e1c123bac6a11c1d1dce0b0809306891dc61e282f70259066e593819a8edf0f14239458f9086163a3b6c585121d1dae35883af0eb11da62b081668ecb0e441c245a1954e1f542d046a786c624cc3534763843e35346b1447988f211f21f2c6570dd907ce0f98aaa83a31a7c0e882710c46073c1f28e8c843f) (q (ReplayFast.packedGroup 6 0x93e127825715711d5669d8d508bc7380c20b87cc8293052455641738dde05ca0a4c1490bc50ea61d486e68e4f0174555471f8572082a2ccc5250b311b9e55684570572080235cc6e71545051629889ef0d72051238ec76709710b7e4b082de898b262440d84c48e1b159410845fb93de10ca192c7a30649056e24682968057056c015457585060b4a105c3af0a89008e14e802281e71c3455640df81be03ca103c0e501f5081666d8c3d0cfa15d2064c20b0192082c10285f6819317dc1038168814f03242fd80a702d51b8e2e28794829f220c0a7888a8d7f260c4bc8386852f12bc14b40cd89ba0334180464181de0cb2319c0b50176169a315c62d0db1174e2d387b70ad62d2c2e9459d8afa16740d4867a82e7190c0b9815c8c4b060c32044c78476131a310c97910761d82308c10113de10ca2ffcaa709761954336439b855e0e6a2fbc45508ba2ae22ccc8970541165615c847a8af7225c315447d90420c3a20cc66b0c6502ae110875f0155036655582e10c4102ae0ef8163154d008e528802316c211f2046c84712e6232455680ab14ea29bc4a5808d0a56036208fc2e10c49036640f88830572223c4488897112a224c52880d9023e0ce206cc16b100e15ec06c85fe823f220c22f8599154a192c08f8419086102364f7808d06fe0ce2046c9730156252c2ca808d0c222a9c2c285f703be0cf2308caa913da2a9412a833c8b2b14ac2ca40ab919225cc4ab884700c60184308894c812302440554141955e0f140a046598c2e19da1eacaad07aa0802210c58d0f390bce4bc873c845708ac43841f783ee1084179441b88362a8a2cac83d0b29130e11284c3154d0b3e4c182cf061d18060ea81d719850a5657c860081eb02d407a402b80562a92130caab12c20a52125c24b04c118c60368726873f05e41cf4621902a2aaa0abc1570ea903c600780f08b7b1c7c556409981321f722c9c8b50d7d1566469863089c30f243714487918218821bbc7db090d0d164b384e0850f196455140238e3a2aba00fc023003e05720d1c027004a057204ecaad013a2a941bf82bf058202a6554862f0ccd02761438aa9155a0ae416082bf06ee0dec1bf883f03fe02740bd8aac813b14bc4bc86871042206c2ac81df068a18bc33389ed0a5e25e4343881b0ab2077c05484bb0b2616e42de8947129602740d14593819219841d28aa2815325e405482c70c2203221a2c773068a05c430885928ab318bc1104287955a0b0455482b906ee0dec41f8aaf050e12cc0a4809312f207fc3d28686873f024c1cf44f18ab213c2223c235088d209e55683c70b05209655684410d19208e30286ea8c03085430044df907e13320c4c8a90311104630280c50bfd073e20881cf09bd20663488588902f218414d885d01a115ce2fc80b701721ac4233857284572cd443640f5846608aa02bc5190f76175a015c02b0296015c07a402f829600bc0a2481581020d6418d4713955a11041e2842c8cb71c4c0b0419b955e0bdc0cd44cd820210b218bc4cd0bba175c0428967062d15c60ba80e50ae1119641d846489df13bc32d87828c631c4431848138b1e10740b3481192ae183a14fcaaf0df2294c14f426184c21ea23f0c5550fc1203e73c86ec901b034433242d585aa1c0a271c29d02ce016427141f3955622ec0f947dd9dda3b8c77a82d71e1a1f7239ec83b0aa51b3e41d873c8c6b2aac367831888ef348423b8d3d0c690c8e2d5838084c31aac2908ce30f92348c1308323043d202e22a842e8e2b225c38a42699a5e09a233bc6771e01201e4be857b121d12261e583c509111e4655683bd0696158c2dd415188ce05423aac7550a051dee55683bd08b210ca16ecdef05b915de2b385d289e315dc238416580f612d20aecced19de2a8c2348aa502ca0572057c0af072e0b841c144a5955206043414473830a1a0a184caa90d6218bc3af4247848e129210fc6ab0a42338c3e484e7061211cc68c8267043e1e44278449f8572127a2e9c9610a32174a24fc5e308be2c94217449d80761d82124c43f04921272223c49f088d0ad617a82b485b30d242a340f581ea05a2084c10905b21c0a2e4c6430dde05aa25bc2510b910af625b82bc8dc705dc3bd415182c205443bd462392c2146418344cb8f161b8a081c103036a02143a2415d82ba05a2023c047036103c606f80f10c4512962658aba841f0404252420b841e082c0b448039e2a141a26bc10f0236135a32cc4e90f92196437d47e19cb2030c15d86ed04da1f820afc3af071505660ac815f02d115a644b85688c43262431047ff9a9a090a3c0c6a10f010476102811c8ffb145430385d68b9f1aac2e747fb87221fe61d583868fef1a442eb422b8c5a08aa3face25011d1bf661e8c510dfa19f43f9c783089e0f7a277c3df09de113c3c145cf89d21f22149c3010526137215ac2b50b9d1fc644b85150b62236443742dd9c06105c27c4293819a0a4a14ac29510120b72149c9bf052616d40b5471f857e0f1c21646f78c5a1c7a372c52f0dc9127624e86f6889715e4225459f8a62167a165c39105951c9e14d87268fdf05c42b147ed907e10b23f5c5ab0d2208420ffc97d03fd043608684dc8bb714542ed415580da05523f4c29b0b0e149415047e79cee09b23ebc0c304d9196e32d83d08f671b0470741439cf209b203ec07d0285) (ReplayFast.packedGroup 6 0xd7c2208def1a322a8c5528469198633640ab81d70f2a34843188df70cfa31441ef840d044a12d423b87e50ffe13a435b85031c9a399c73d800b0a6a14f427383490a921c2c1378f411e2a39347338e7b0e1631441128d19006e1a8c37681e71cee34bc730823d1cb10e161d782b901c62a8c1f18519070a259c1a386d88453077c11040e38572038c4ac895108da057a071caa302020ebc15c81750966146432d8aa3096614641f18657093e2a8c25985a90b16110428c81750202066c15c8aa50b1e0a74114821d07c60cb411081df05be038c32884630215196e55582e109420e2c1f1838d068e02142ec8aa5065a1ca421f843902022c9432082010f1e06d232bc561068d0b7e01d82df02cd12ce0ba86d883372abc259819a84530ae4114450b831e1b6a081c6910205096614d850b04b111e623c87c90df61ccc0ab43bb871a0eea015c02b154918d63c1815d0f6118c63f28763097e180611285948adf0e5c2b745ff98a219f40e643559986022a015c35906aa00aa2e7c39712ce121216accc3094d042616a81088b2f055c3d845959a5a1ec22c3c51912ae21aa2b3caa71a5e089469b87fe8117022c3e486fb0e661e5a29fcaa3198611a42e74533892e330a0f2c53303c9148671387408a07389c3ab408f9c4e023a276ce250ead13ae360853e89d31b0470844e78d4214fa269c6a11c21090e6a78242897f353c3d444b58c02349a0eac1d51a4912a60ea8d2680170754005441b883613aa253c41b09d9125e20d8d2288f31aac274441f8d561482045c08b09d1106631a8586882715b4556410f8796043a011c023155d100e37a84a887df01a428143cf80d2106212fc95d04bd0f36220869e85a319c416843918b52165a103c2b90d6905de0bb820682b70b940ad41f7892e07da1c1c76f155d0bf625985fe85c701ac31842cf88f22aba163c8c305c50a5e4f782ce850f20ec33741e58a6a1dcc0f24239811614820a4caa71a5a113c3aa40bf82f62a9a030c17d0b39014650a8a2105f605245548287155205240b88aa3142a289445d82fb017e0e1c1c08aad05820afc2b181c700c20f144b3867101d22a940258221007a077c12d869100a2104c13384b50a320e443dc4061852e2aa445d82fb017e0e0455682c1057e071c1e28387007a012c110805104b6099c55488bb05f602fc1c0883f154608e455682c1057e071c11081df007a1a443338149070e259c0308a250a320e441a388d90ace1c541df84b10ba10a5e552817b09ce2a9a143c183017205c435880b7079a0efc096873f04d226dc41082fd12c22ab42de85f90cb61a7a134c9ef040217e455640bf955a0f140a480bf154619c45528aa9030600f411a804b07620eac17d8267955a08dc1f740bf9552052450a8a21144a0bec55680bf032e0ec41d5821f094e03bc1e283bf091e08dc24c804b007a19a4384841f080502fe17d88bb02922aa455683b1075605c42b1838303060f140bd8237154e1a54025803d017e19a402885f7086d087e32886530ea22a920a4caa90d1e230c33588c105160522102c26704d105260a480b503061a0a0a4c77d19862a8c0a4828912c2060c55685111e2a287445d8e83116e0bec3ec848f052e05ec7768aa71a5a105c70181d703aa169c68c8d25187a1aac1438477001614d46f7853d0a863b644b08cdb1cb231446ad867d0b1608143e5865709da1a84277821f1c1e0b746fc86b71c4a393c3ab808f1cc2399c73e854d04a61f843f8801a82932a8c45d84d312c2146416385ab155202dc05c8149017202dc0b886b1079e0ad41428307097e2ab20a4c68f0512052455244d391760a9c55482c7016e02e441244bf85720dba163c5951559097e4498619097d04664f784590605043e1de82f1021e097a050caa5058e194426980a1023109a63f982688cb70a1432d40d392ce24fc1c340c5818a034c26c469f82021d4c18343ef8bee19a4219427187de09c478446578c861bbc2e8436582222aaa04dc365013622322dcc4e71549167e1d7823e8a4f396432b44f585ee0a5a264c96108da0d12068c51901a102460fa8359012106ce04181b283df004c006827503dd12a60b3863d0dc50ff63e3879909fe13d213ec27d07f91086352860e880b16e42bf86e485c71c44254413794ba1db207ec13700c903e641f82b9055e0ef407c87e90c221a7a07cc0f900260b045558275077a20fc15c829b0b3e0a8429287e902d62dac2fd807b01fa2aac203835b09920a1401640fd92ce19d2016caab00f600b207cc83f05720a6c150852b107e0ae42938aa50ac603e416080fd030a108207ecaa30a320ef415c883f055e149c3d2829b054214c42b18611135a0b8c0ef81710f462aa407e8525154e0c04202857f02cd1e9641f82b90fd11e8e4d589b11119161e18d831912ce0a14437452785360a844f685270b0d167e4cf8997111905364c189790711052e552814d0b3e052a3adc29d155d0a4615f829085a3193c16841f98eb607e455346ad80b21ab2312c625155101be316806e8b2f1f5429789790b2d1e565528cd908d21d823b9c4770f95066640681988b8f245c403454192ce171a285c50b10d514fe29f854109fe383a281c97910361e2c44144e793da02fa0abc6ab09cd00a644a889302ae00a4281476199c61f22364caab033e1b22224c1530891))))) (q (q (q (ReplayFast.packedGroup 6 0x28ca065caa71a5e089427940bb8c2e006c30f8676812734dc034c2250ec5018e0a48d1908ed017e20389670e0d013e2b78aaa809304043bd401d955201242438aab05da0f1424680011072206c00e86470126120c2fd843f087218443be8aa30a3208ac435828512ce0c7c02784ad06a6067c25b822d044d007600e8aa9090e2aac2858891112e0f140008aa714a61be417f81a503be2d1426d80ff03061e7c19e401d890e2aac5518aa9030601a4031801d033a056c776805d11a23a0c72c8a250246287444b889102f62a9c36a8cc303ae34640ea8d2d0eaa0bb41e2848d090612ec00585351c8a20e420b8ed91312206c70180011ab61b643e58c51187a098c045867d0a863484253841b06921c143c185470f6637e437987711c1639943e38e7b0a4e1c2c37686d11dc23be432f855d01961464553818310ee26dc02f80ff05361e74358809106f2132405d40cb8fa2336c0658283050237bc0b98271039d032e7418ed91556017472284171c06225c4488aa70daa075c0ea8d2d0eaa002c29a87cb04c6150c1a485470de630f40458d210cfa106c25387050f661dc47328e7b0e161b440c1815b1dda3be42ae82ed078a123424184bb0196259c42f859b1bde05cc1328f150fb9032e28c8aa703060f141e685fb0d7a017c358829b01220de405dc0c5068d00760bd8aa90306121c55588391312206c26784c50db2216442b885510b62a9c17683c5091a060c24184bb112200040ad801d0d6202ec3ce80e501fe0ffc4db87af081621dc380401d8306056c42c885710aa216c55382ed078a12342418891107202441bc80cb068e0a6c22480c7037a0074193832f01fe0c8c22880e38f3a158a065c06300ce045408284a2818f03441ae40bd92ae0a1a050cdf90819024e23a81c705821a52048c1df044101265548aa5000201240498195032e1ac42b184810121024e17b848706c901262578048812314bc4f6881b061d023e529831080932a944f68063103605ec01c40478092011a03ec7f50042023a02cc4790f2a3312026c1610b1a039410c402b8ee21484010c4ff1c15006604982e702c90026551802b017a002401083c707921ac400c818d12ce0ae4233849f154a087402681df033601f402c8aab03ba032c348816d0a320d1c2b0809115560b243ec85510cd50246019853103b6121c0b3407d954a14bc1d2405983ba032c3488aab02a601640a98aa50d9a148c2898897098101662bb816a809b0f1c1e486b1067900862ec819b00120f1c1e486b115560ae434b8019031a119c1eb8aa5043a0f2c1de802104660772010caab12a22a940b683e30b5205d43a2858b045215840108aa5090e1712010c1eb021601340508021147229bc4ed8490809b00ec32e81668033002455582b9078e0f24358801907ae254c042804d0d2208cc28c8346809b0f1c1e486b103b900660638967010a0f1c1e486b107c614641a3400980b20c8400487ab094205d410382e100560ebc15c83c908ce1ac400c846b07160f8c2d48967072a0e3428c86d30baa18340428091085e116c2298703036a06dc0758719058a013202cc02b017901360b484ab03ed002610382e10642066c1d782b90f6e01f41e583bd07921ac439d846b0716259c28c804d08ce05b42d485cf0da6157c07185190326107410e80590076059c31481530c9600244ec89c710d2048421840e38bb22a9203ec02b057210b2004c64b066a26fc00489cd0c0500865228a4b0a3216a422486d30c12182c19a83f1004227640c4404d831a02141a340378572117c21b402b83360ae42208b25020210fc5518037017202ec05a80b70416013419082e1056e18bc03e8633090a183c042856500562a8c3db8519043a1c6c077863f097a03ec0b580ff068204a4218402b954a117c12a8147057a00ac1fa83f7063101f601b80b9009a0c8431780b7056e2a8c05a85190572082c05d843f08722c941d784a101ca0a541138691045a0d1c2eb8201010a183422d81b50e0604240cf83ba809b11046f780371ab6330c0eb800b18a2022c2548535046202d461e867d092e10a43e584e71546146415c820b016e02ec05c843f087204045928aab1c8618cc2c583491a3208940ba817b08363d043b18df709d2013407181f503e2040c03e86910ee20d1c2b081510572082c59282b5050a0f320a8c6b102a205c43ce8aa519b207240e58469037208141da8d2f1d061adc1af81e71e2a39342a481be820705d411340e3954600dc555863302ea02ec59281c1056a0fdc1f9810301c5070615c8441164a040421c843f1546330c01b8aab0c6605ec7a0804d1bde356c1128c51011602d461e867d092e346420d87631bee075c25484290f9613a40ba800b0a6a08c42738e430692082c05d858b0a3202dc05c86b102a205c40bb8227154a33647768691045a11a410283470ffa1adc2068561003639342818ed91cce153478a82010372116c741835f07b906fe27e87210d46399c73e826d0a9d06e628c858f05bd0136555863302ea082c0ef8255042a2a9410e81b904ae05d428c80b9075e06fc0e081c30e061e740e286b1051a0ad41a88285009a21a441d83888373038c15a86b10f3a03fc297836a81c70fdc1f981b8806f127c0ba83af0572038c2358e43155611ec741843f08720e142b586d9187a356c110804b04ae) (q (ReplayFast.packedGroup 6 0x1c2c37883ac817f2a941598aa9017e2ab42978aab072602e405b8441055e119c10c89ed01ca1ac413a8151029a11f205fcaad05660af455180bf01f50af655180bf1546336461e8c510cfa0734741841f1a32075402c84771ab61f2c7018def0eea39140f2834106923b645558d21154a11a431881eb1bee393478a81ff1cb2073c0eb805d1cc21bcc38586f1057902fe17f80be81f73c54552846912ae20ec61e841f1a32075402c84771ab61f2c72281f503ca0d041a48aa90b563b645558d2119b20dd41bf837d016e02e4628814d08ce14bc33e85c1039a330c318820503d60b7472684fd05760d9472c82ff0d0e2a9c41081750ae60e44072801b01f63bb40a143ad9db20af21c8c41110450d960ff8aa4857b3b84166865f0a0e0a1c1b2820285670acc556402d95560bbc01642b3857a0acc5518aab09421464139869d010a255c1f1834685ff2a9432a89ed0a5e1f541b542b395462a9c15e8aab04e6255c28c8aa507260b844f686bf0a5e1f542d483ad05fd013622083bd055a0134159842c85ff1194324836a857b0af41ee8aad154a27b47768def1c06089420f8d1903aa016423b8cd91986055c6908aa308d21f943ff87751c8a105c153853d0a860d2476c8aab1552356c3b181eb1bee39340ff8e59039e075c02e850b1cc2094c3f3878d0ab60f7c77086f104d63a0c27d82dd1e2a032c17f8f011e06274c1c8846487bf197c1468203050e3c5428342bd9c8a336466181571a3201646908aa5154611a43f283dd044a356c3b181eb1c9a2ab420f81d508ee1ffc20b8e031bde0a9c29e854306922aac6f78df703d62aa41f483bd1c061dd428c84a11db22a9415e81ff15490af672c81cf03ae01742858e6104a61f9c1648f15052a080c14385071e161e3415e8ee10de23a0c04e895703a60ce418383e308120a1432083fe836b3bb476c8d190de23b8432f8ef50fc60b5c783847f003603b427d86370d0a06d2175c5490de21bcc17543dd954a2a8c553833d03be27b432a852f06d502662ad8098874f01741c54059883e01621d0caaf14aa1d0a10ac97d042903be51e86f914a603ba1a2ce031bde1dd40f5818e854b0a1c101426785ba0e9a094c12905b908ee554822f845e146a0c7cdf7039e075c19341878fce094c19140c1868a166202ac055154502c64bc85a909a901562ec8aa9155a0f14058844d04b6094402a883b0fda061c21f82f704cd015655680b1089a077c1ee8055078a063c553823b0df201441f3857d018225e44a881a884772aa40a08aac835316642e84187816a0bdc3fd40b183062aa2030c59900c21fa202ac18f154e2aa455582e5030e015441d89790b3206a422681df01621be40fb819681632aa455681a9016107de4f783388353060c55441879556063c553883f07be11340ef83f114a61be41f3857d035208ec4bc87e9054227942958aa9155a11340ef82a50326063c55386f914a6094412d8aab05ca0f1424681f7046e07e4133819f07421b240c38407050a179c04284dd0ab2194c271423b95521134128825b05ca16dc05a83ab007a08ec1f743f195522ab41ef80b087df2ab41e2826681630fbc1ec83db01621a0a1f7caab05ca16b455443df83062aa21eec713055e2ab21e8caad0876202a04bc78d1e16141c2a486f10de63b8416f8ef5012d0f3e4ba872e80c3018455343c3998611e2067c579019d0eee3e287db1575063e554818f0e710ed620b84ec874f13ec135438b8a921cac1934143856a13ec129814306450e260458cc285ff156c17f42eb9dc20b7c15e865f052a0baa1c3c52504150c461648eed06210e16143820286cb00d42ad82c907d23bb21aec6f10a0e3b8432f43519dc20af21a0ce03082e150a103cdef040d0cbe2f283278de61c2c191c55506231e3417fc2951e160bae1018507050d07461f08e7903a109ae73b826a85cf140478442df881e155a166c40f1df50b263688556857b1b4477d42bb9cce39f215ace650a950aae7328e7c8017002c29b42a7801614d214acf410a110a367a0851e850f3d0421e427b810a11c2138c967127a0e1a136c5751555045604581148337066c553406780ce0fba0bcc067079d05461758150803305e400c42658ce62ab212bc217083505de1e18176842f11e424b41eb9bde07aa10ac57b0bc1082e4be830e828b0a840a2888c840f37dc2f18e4c8177196430c80ba83f310e422a843283ef10fc24d83a7098d07c608084948393110408081f081873bb472c80c309f61bb47708ef50cbe141c01a82030f5a141478382d71e023c0c0e4847e83eb37bc70184170f0107c64a886ce83d737dc2f141b78c861bbc0db41d79cb2075a0edc3af054e1d620ebc2bb004239920e7ce590a96151c732805d1c86048a010c4ed0042140a0e5c6ed1e023c0c73b81c993a6109c36241c785ba1f5a0dece030f6606f20e1cdf91c1604e20e0c41709ed06fe6a281f91a8506f620b8770837318443f441b78d9605720dac7b1034b1e0c16e419b8e9a112a067c0cf0bf906561d78194832f2a9c529859c832b0ae4235418992ae15020b9c3fd1c99024e6978093154d059610b82cd02d50546155827a828f190c1e8412982e60812091cdf70211045633e849681271ef4049410b8f7a1f92084c4e90055040e2b1833881d303a408c40bd919202f2077c1ed00a2) (ReplayFast.packedGroup 6 0xf434884490766135a084caaf03060db201cc019155a001c55482b900b204245518aa504360c84093883b0d620a640b880e5043a059c35780390242133419d4127954a2a9c3ea821b0caa294c00c82b903b6163c14e821d099a0dac01c852305260fb4090833a8213016400c8aad1552001c55180cb954a0ae40ca80b701722a9c3ea821b0a32195436b83af0a8a0adc0b8821d06d614a401c8167024e0484266886880b32aa455680090031001e556800702822aa2003c019155a001c1de86e6800f001c5528143155a0164511817b0b4101660658aa51546001c4c4898b0516050c5558d5b00b2163c14e85610b0228641794059800e006455682b900b215b46f740599d062a9c1128aa5154611a468c80591a42336466181570fca34bc15d87051bee107c0ea84770486390c09182a704c613ac1a48f151556050c2228179081a04e4726872b029a0b5c27e40cb85fe2a8a003c00705fe2a8a003c007154e05ec55640079c86346461e80591a42107c0ea84770ace0a9c1318aa7044a34bc69b801902ee356c3b184eb06922a945518aa90b5619f45558143088a3bb42348aad1db2336415c80b9016e0e446288467019637e408485491e2a330c00381391c9a1cac0aa825306461f9c27e81e701e637ba0bccd1919b20e44065415592c2162c28c8f011e06006c4e786cd0c0e148c3cd815500ae13043da87df03b105de556817702f62a9a0bbcaab1546050c45b8aa7155205d41108519103e05e40bb42219e2a2a9c1128d19187a01646908d2f1a6e00645568aab1546050c6ad8763083e075423b85671c862a942348cd90722032c6fc810905720a9c13184eb06922aa40ba8cc30cfa11147768ed91d06314400381391c9a1cac1c5814d1e023c0c16184fd07ae108c16b8def07320e3c1278220855b16bc14e414395460bfc0a141879cb239340eb818682870ab45518aa91556254c2d4858b0cfa3c547218c3d083e34640ea805908ee356c3e581e51a4234bc69b8aa7044a1d8c27583491dda2a942348aad19b20e440bd80cb1bf2042462881431cb2390c61e841f1a32075402c84771ab61f2c0f28d211a6e08943b184eb069237e408482b509d22ab40bd801905722aac4a985a90b1619f478a81751dda2a942348ed919b2330c00381391c9a075c73082530d360ce4348822d046a116c229879b06be006c15e41439bde1dac0a181e719850ab655182ff1d0630f420f8d1903aa016423b8aad15562a8c6ad87cb03ca396455284691c86348466c8aa71a5e08941c8817b1a6e1d8c06584eb1bf20d242748109056a314433e8f15055a04e40038cc2873f105c27c42bb99b20aec55242d7987a314416b4391987a17fa1b4c2cd09f10c3e02e830f15550b3668c834f0036007c16643639a320da41b1830f0c690d963b8832e83fb3b64776870b0f1a09bc2ad829504060a1c283865f1dc207f439386f086bb390c156430f837e14e43624265876a0992156ceed1cb23b6415642438ffe1804121430b89be188a15dcaa3198611a42cb42ad83ae393473081fc84cb39640eb82b5064d061e730818684c322ec2654229955202e419e421989fa025a00cc019155907f6379870b0f1a156c19382951e023c0c101842713a60a1c362835c839b156c06140bf856a3b6473082bb029a0c9c7368e6f06d21efa00ccaa513da02fc00c895315522a8c29785a900ce0bfc2c58aa702ea073418583a50b8a077c11385610d221d120e6c9ed08c9050e72684fd05763b6472c81cf09f61f5c0a1825301da0eb41b4826a837b16a40fe8787082905363858ed90a921bc412983ac80330064721841f1a32075402c84771ab61f2c6908cd91986055c5528aa308d218c40de8e030f663c5474181e506820d2405f814d1dda0bfc55380cb1bf2382c09c8e4d02f607fc0e5ced91cb2075c15a8e610e161bcc19381cb075905365528aa9083e34640ea805908ee356c3e580191c8607941a083491e2a348466c8cc302ae2a8c234863105fe032c0a68441055e09920a6cdf90bc6393470187b31d063b646f782dd03fe13f472c81cf03ae0efc27d86f30e16203c1d6404d851e098200ccaad1552006415781cd017e2aa455289ed00322a8c026852f029a2a944f6852f00ce05d428c8176839b110405b80b90d1905de2d48aa5034e0f8c11487470aa21da20a6c27305c20abc1c980b70172053423386af01ca15cc410830e809b0bfc5534019809a30f420f8d1903aa016423b8d5b0f96380c6f7877503ca0d0420b87f5017e258400c8eed00ba2aa46908cd9154a3b642858c510cfa07fc0e68e590a8e2a8c23482ff0c62032c0f58df705ba075c12987d702ee3a0c41d897904ea166478a801b064505de61e841f1a32075402c84771ab61f2c7018def0eea07941a084170fea2a940ff8d2119b2314433e81cd009a2aa455184690c6207ac17f80cb05ba393c2858f1501f5013655382ff15450066554817706ca0ab422083bd0432039402686b100310d9655382ff154505de55480bf12c20a441b281770d622a8c1cf83e30a32158c1a381d311ea188a1b2caa705fe2a8a16bc67d03cd0b363d884c30f05070670181c0857b1f9c19140359dc60b3432f85070fc600d416b8203077e0a1a159c605042109d629785a912f20e420a8ce4d01f737dc76c8e59039e075c02e8e610de6))) (q (ReplayFast.packedGroup 6 0x1f2c27385d91c061dd43fa825703d60ed42a48df703ae094c72c8cc30eee34b478a8eed1c9a39843f3878d0ab6030c2d585a916960de4741857700e9030e76c84171bde30f420f8d1902be0754003867d18a20e2423b853d0f96139c2ec8e030eea1fd412b81eb076a15246fb81d704a63bb472c8e4d1cc21f9c3c6855b19861ddc28c8d2d1e2a25842c580751d0620ec4bc87d90b3205ac17980bd954e19345298a1f143612642da811b085501d672c8e4d1cc234642538ed9018606d416e8cdb04c6081200ccaab15520064084406b86421ac40ca401980ea39146f78c3d083e34640af81d5000e19f4628838908ee14f46ad87cb09ce0d24555805d0bb207d42a48e030eea3c5400c8eed082e3b645518cc304ae01ac6fb81eb1d06393441d895712f216a43958599017a094c72c81871cc2006c1a787e7098609d4068801f075a336c40c8d2d031d01d67228def187a107c68c815f03aa001c33e8c51071211dc29e8d5b0f96139c1a48aab00ba17640fa85491c061dd478a82e1003212847768ed91546330c12b8df703d63934395825300d63a0c41d895714de29d44a589790b32015c19181870fce07fc27e8cdb05ba0814677801f0346190c06982c5050a049c0ed80750dd5034e28c83070c261a4c40b40758c0a06da02bc97912ae015c05d801b0dd6035412f406b9556017472281f503d6393439585491bde380c3ba8eed1db20c9c07d82bd1e023c0c0ff84fd084a274466d8128806b234c31040199c8a30f420f8d1903aa001c33e8c51071211dc6ad87cb1bde095c0918cc30eee05ec6968aa71552060c55583c5092612ec55182ed02be14f427383491e2a17640fc8e03003a07ac03580071552176400e83c503f205ec6968aa703062aac24984ad05da08dc25d8aa3143a287c50d8019000e2aa41e281f903062aac24984ad05da08dc5518519045a00d42d580d3007a0eac38440359556128400382ed1552060c5518519078a08dc24984ad03f208b40ec89670b36057449e8e8312ca257461e867d18a2356c12b85d903d6380c78a8d1902f634b466184a7154e39146f7841f02be07541c484770a7a1f2c27383491dda01d472c897d047a207c06c8cdb0a5620f43f98163029e0b743ed8443006903665548aab09421614198833f049a259c1388779063617e413d8662803317ec3f6842d01c6396406c8e83003216ac145803d0096024410f82350e12067c1d5834c80d70854555805d1c8a30f420f8d1903aa001c33e8c51071211dc6ad87cb1bde095c09181eb1c9a1cac701817b1a5a330c2538777154e2aa40c183c5092612b41768237154614640af853d09ce0d242508eed1db208b44b3895703b2166c741815d0e1601ac11e833119b60c743f983eb05ba3c0410c42158bf61fb421681fb1cb208543108a21144a036210ace8300d6006403987ef051507ee1e287ed0bf600740bd8aa70306124c25d881f0686038c3c984511316288c510829d0ac60a2c27880e5064a085206cc12f154e14644bc837f0af60de404882930c9a255c22440199db239146f78c3d083e34640af81d5000e19f4628838908ee14f46ad87cb09ce0d24555805d04ae048c2a48aa90bb207ac726872b04a63bb473087e70f1a156c78a8183094201d400c80d906e20de2071c34303f6114407140759db239146f78c3d083e34640af81d5000e19f4628838908ee14f46ad87cb09ce0d24555805d04ae048c2a485d903d6393439582531e2a12847768e610fce1e342ad83e500323b84348865f1dea089c3f181df1e0e01d4076422d887e2aa455584a1079a09341168353096e089a126c43f15522aac25083cd050a08b418f8227071a12da120c83f10760e0200cced91dda2aac02e8e45187a107c68c81d5198611e423b87cb03ea1794385878d1c0619f46f78257048207ac1f28ee10cbe3bd43f18f0705ce006412642cd81da0cba161cdf703d6061a15ec05d0a9207f2071c0ff01c50aee15c846a855b16a43c38aba84af346466184791a422a8c12b8241049d0a6611a83a281e303c4358401980321dfa135c30f0ec5093e3b18685049d098e3c18685036d093e68c86310ec6130c0db401980060062126c34f0f4e07643fe408181020d6420c406b9db23bb4555805d1cb217947228e4d1cc21f9c3c6854704a6025c1f280ed013201ac20b847f059a1e82121caa909c21ac4333422d8d2208b41a3819f024d015e2d48f011e0607444e889d302a6015a110c97511921272109c213096d079e73084170419017e142805e83b72aac250808106b20b8418c41d992c2259c06c40359ab6107c68c81d508f211dc3e5877504ae129c25f8df700422aa476c8aab1c8a017472685490e561bcc385878d0ab613f43788ee1006a3bd432f847f0fc63c1c3d3801f082e0f820e8c0bb0f0a19da0c7c1d1049a390c02e826a82f3398404b417780361e6c3da87bb0ced057e0ea82a68033105c1b4400780322ab400383bd0dcd00b61c9802c82ab0e3433441438a321fdc1134139954a2a9c3ea865506d6148c1494127850a021447a831880b31ecc76c8df71c161f1c0c780fb01da39341e98e44807316cc15640079552001c55681091552001c556805900720f2c1e383c915462a9455387d500321ac40ca865514a60ae4170815f12b2146410e85cb137e0dac2918293030a) (q (ReplayFast.packedGroup 6 0x30f420f8d1903aa330c23c8477154619f420b8ed91552356c2ec842f0d6207943e58c511c060d044f7845508ba0cf412b87b303be0954128813d02661fd45538d2d19da08146fc81c3076a016472c81d7056a094c02f806514a63bb433e8c3d107625e42d48a6f14ea04bc2cc80570daa0c8c0e087d680cb3a0c139835c80bf2aac2508299033e09b202cc97d021e0bc440f816307f2194c295819d026e00c4147826d09422aaa01ec5830033006401e8367155100f6003801900be00f4721805915522ab43c883bd0092019404040599546146466189611ab62aa433e8019000e30f45568791077a1164024818105f201cc032843318a21ddc098805909a2029201ecaa3155a012401e862280bf2ab402f8e45187a107c68c815f1bde356c11881d5198611e423b87cb09ce0d2455580191552001c1a5867d052231443588257067a096c128807880bf2ab40038aa300322aa41de806500922aac250879105de01ec228833300be0c62052cdef1ab6107c68c81d508f211dc3e5815f0462139c6fb84e900fa073c6288aa908b20ef41df8e591db23c542ec8791086607e40f5800d002a02dc0c0843f03ae3934054833d0096094c7308aa71a5a096c1af87e70daa129c1d6878304cd00f6554851912c20d2c14888f50d620d1c348803d03021e42040caa30a3225841748aa9116e25f40068015016e0604054833d007a02ac55381df0d2214ac1d9830d14aa0fb41a3890f0802029203cc459077a37bc6fb84e915560b841df8e451e2a17643c884330b7607e40f5807b087e39340cf80fb080e0dcc74140759db20baa02ccd19198611e46908aa30c62016403c81b680cb20fc2dd40599a3230f466184791a422a8c12b81470c61006600c8aac809b2aac00d80ed112e145404040198032050455440199546001c554801912c2146402684e104aa05d440c8229067a090c0e285ab0bf20f1c2de81430d2a13341e68285101209dc0a98821020a088a026c04d082e37bc20f8d1902be07540038c51071211dc29e8d5b0f96139c2ec8e030eea1fd478a8019090e34845538d2d14a634dc02c8e4303ea01d42d285ab0b520a2c1f6833d1d06194c0ef80cd03c639640324075883e34640ea800718a20e2423b8d5b0f96176402c8e4303ea34846968d370a32013420b8def02be14f42738e030eea1fd478a801912c23bb476c858b00ea34b455380070bb23c546618ed9082e37bc61e841f1a32057c0ea867d18a20e2423b853d1ab61f2c2738e030eea1fd40fa8019088a15246908d37047a336c1c8824f03d63934395825305aa25f445b881f026e11bc48889131dda13bc09382dd017a13f474187e714de29d40e88322817b1cac0a6839f09f901d672c82b500ca3a0c41d82f312f229bc53a80c307f616640de81bf00361d8c1614065856a3bb476c80bf1c9a07ac3b1830f0d0a0b3202ccd19000e31441c48d211a5a34dc00c8aa7058e294c02684171bde107c0af81d508ee14f46ad87cb09ce2aa42ec8e030eea1fd478a84871dda3b6417080590b4a16ac2d4828b07da0a7419e8e8302e2019432987c103be096c12885b5019a0c040f1829b012a17bc2f684510542158c120872d06720eac1ca84550656082405e4059803234b402680070bb23c5402c8aa70a32121c4b0897d103e22dc09b8913122a244447288eb0c460d1c37589db13b21a240a983bb0a760fb425840599cb200644b0858b00ba146420b8def187a107c68c815f03aa19f4628838908ee14f46ad87cb09ce380c3ba87f51dda3b646618257094e37dc0f583b50a92075c12980591d0620ec4bc80c30b3206fc00d8783038e0c8a02cc1eb1bde37dc701877512c2072c02c80751c9d02f63b1834480eb1a140d2404d85ee0f145548183025a12b40bd8d2d154e001c0fc8aa3082e37bc61e841f1a32057c0ea867d18a20e2423b853d1ab61f2c27385d91c061dd43fa8019090e330c12b84a71bee07ac1da804d05ee0f145548183025a12b411b81f902f6176476c807502f62a9c028896112fa207c09b88e50c460f340fd836e80eb39640eb80750b5616a401e80e30e1101d602e8aa700a22aa42ec8f151ab62584776858b00ea25842c58aa7058e0f142438a1b017a034c1bc80d502ce19ac06c853a80eb188403a806d037e006c3c182dd1c9e3a0c3eb817880eb25842c582c7078a121c069837900ea14ec41e80d880eb0a7406a8166809b390c02685a50b560a2c1f6803d0096024410f823503c60d7c03a404d800e176461e867d18a2095c0f58e431c9a107c68c81d5071211dc3e58def1c061dd41da8df71a5a330c2538777154e014420b815f0a7a139c3fa8f151dda3b6409489610b16390c00385d9187a19f4628825703d637bc6fb8cc30eee34b45538051082e107c68c815f03aa0e2423b853d0f96139c70187750fea3c547768ed9141e02f40618e83009a046a094c6211d06046c093c6211d0625842c58c51187a25f440f8445047a04dc3958cdb12262444237870b09de0b7427e809702ee27ac1bb411b839e075c03a86f30e160d8c3c682dd039901364be804d0213181c35940e3871a1fe206cc68904b1035617b83c502e2194c2b982690fa5034e4b0858b0a321ff41a385d111ea0c2a061c83b12f206a203aced9082e37bc61e841f1a32057c0ea80070cfa31441c484770a7a) (ReplayFast.packedGroup 6 0x2aa400c8aaf00ca030455685d900d60f2406540c19546174c55540979546174c55540659552019455682b900d6115c1ea40659546174c555402b80ca356c6f78c3d083e2a9466d83c309520a9c1188ed91d062aa400c8aaf155a3c542ec8e0318a2105c2a1867d02de25f429984290f961dd43fa8aa319861edc28c85d3155639140fa802b0cce036405c80b70186119c0268eed003a1664055801b11220e9c2e480c08057356c61e841f154a0f0c2548aad18a219f429984290f96176420b8def054e08c470185430eea1fd4032897d1e2a3b647418019155e2a9c01586f908b203e404b83388183393412581ea809b1e44552402b9dda25f46ad8019155e37bc55386e10df20e846fb81eb02022aac722802b1c9a0e9c00d81090a4a0132032cd5b1bde30f420f8aa519b60f0c25482a704623b647418aa90032396478a85d91c06314420b85430cfa14cc21487cb0eea1fd401b875f0cf2036405b869101862a8c66185d31556391402e81f50a8e1794379870b075a0f940f5824b0c861bbc03280998f223bb201bcd5b07860204551402f95560b842338aa504aa117c38f82b7006e121407b80dd01be021401783f507ee1e2203ac7b70186190c37780fd0cf5000e0618e591d0601d402e82e100ca000c28a86070c1e0b142ee89670be9020620b8def187a107c25482a7046205243e584e71c061dd43fa8e5918a219f42e9853315563914370805d024607ac0e785e51c9a1c2c730805680eb2aac721856b12c216c403a404b8dc20b0a010cd5b0496330a00ccaad02f6006200ec83f107a19ac26f869501c20c0a00cc007003203e40104019955a2a9c00c8021143a001c272804b003a20fc1e28aa3047a19ac41e8aa50c7a080421680e903e100760038105155a012c55380070032008450f8a1d1546174c55582ed022202044be801d078a139440f81010131020655385850bb22a943ea82fc8097001c00c8021143a2a9c2728aad14362aa455185d315560b94040883f078a08dc08884ad0cd60354216872d00960552040caa301de181c00180070ba62aac17285190f6e2a9c554808112ce03042d580db05fd0206038801900420b94556811114262aa4003860f0892020400e8599051617c42f7873f0cd903be00c80071546174c555815b155a0f140108a131436287c0778019000e2a8c2e98aab02b63bb402e8e591bde3914553844f187a107c6618479095205246968c510cfa085c69b87ff1ab61b846fb802b0bca002c11884e709d201f40548f15155a008450f89570e3e3a0c0f5870b07ca09bc39b855b0202006c7858ed90c7103be28c84850aca05ac098867501de176415c8435027103be308812e8183062406040db85ee12341088317010a09fc078868a81871594159402187062ab200cc00700322a8c55685d30db62aaa00cc0fb000e2a9c37c802101862ab43ea801d01f21a0406d848d1546107400c40db955615ac4b08051147a03bc06d82791316176a010caa9000e0084556850b1556174c55140fd91220a6c0a9870c8157207c4be8255028a191c07b8268804303ec00380f9000e2a9455680c301f62a9c37c802102de25f400e83c50156001c55185d302b62aaa055c81f0202026441f883d015619aa07ccaa70df2294c0be83e681570ce4329811881330a6c2cc888b0c8e05ac295861102ce03f41154097820203e2026c5ab015500866f780071ab62a9461e841f19b60f0c5568c510cfa14cc3708df70186380c25481490f961dd40f58f15082e0a9c11885430fea03ec55386f91a5a39640e781d705ee041c77683c503f208dc0808021107e20ec3f683391d062a8c661845d0e1614642e9826f155639141f2848d00ba1cdc04c847f09f60b7437e81b703b208b2010c0c3000e03ec55386f9155a041c080829b082e380c6ad8def187a107c1e184a9054e08c42a181490f961dd43fa8c510cfa14cc37081eb1bee00840eb83c51dda0bdc72c8f15091e2a8c2e98aab1c8a017472680ed1cc23b6402680971d0625e40dc8586820f001c082c15b1546174c55541018c0a15942be81df01221fac11340fb87062ab2076ce5900ba0782061c0070186174c55140e38cea0662061caab155a1b6c06140d98b56199a061caa7000e030c37c8aad05722aac55480d90faa1c7c32a819b010216a44088aa30f6e14642c780bf066e0f14080842c81b317645524081875e0ae404085a31546056c06540d38f6e183c33a80d102d5030e556836d155502fe2af83b8817b017439540a980ba1522052c64b0c9a2a942c48aa681030f641ed86b1057501ee61e877680332a9c3ea801d05160a2427a81670afe0d82003c007155e1df400c405982a6273402c402b89a600aa03ccaa90d621d7a03ac10700e7151c032ced9003614741b2405f9552095411440598f9e054a01ec0e502fe12f2016caab050600b2003c0070032160c55683bd1dda0f241e582af0882209c3be8f15187a107c68c81d5198611e423b8aa30a3200f433e84171db22aa46ad85d9085e1ac40f287cb18a2380c1a089ef08aa117419e82570f66077c12a8251026604f43fa8aa700be33b41028a5300b22584163848703da1f040c2870f02da16941308467038a0f4c741807301da37e40e1826480af07f41f48074807b00f455683bd079200641578441000e209c3be8f150796)))) (q (q (ReplayFast.packedGroup 6 0x1b840f58e4d01da39841378ed9029a3a0c07c8957107616a4068860f018e006c02483108033001c20e8aa70faa002403080068013002400385d3154500265568aa90012060c001400995522aac0048aaf000601ac0078041031600642ec80cb154500260018aa902ea008c004895705722abc0038aa30a321edc20e80bf007600ac1e589890072021c26685c501c500ae2ec8aa3154e2abc52982b90006061410e813880471764552400992ae0ae40038457077a2a8c28c820f0f6e02fc004832d0c7e18f401d8131089100862288562803b0a5c19c40038006001a00cc45705720ea41ea83af0d31000e00e802f03fe000c4ab8aa30a321edc00e8019155e2324010802f14a2023405f80230b521754068852d10760a740258aab14ea0fec0c98aa50c12182c0158602805f00645578003003a255c017803515461edc28c80bf00b229d401b804d155900de4ab87b70a3202fc0c9858f053a00da02ccaaf15461074110404d877a1b9a01bca510a5a00dc044881d00b21b1a025caaf14a2164c30e40358b52000a017c5d91549008600c8aaf003a2a9c52a80031192255c2d489750b0a2a8c3db851901f2112441d80fd0bd204d4309401d800600bc41d801d12ae006455785a912f200845378a7515461edc28c84850ba614b406883fb1556182430582ad066a00ac55287d1006d00ae170809d12f220ec3af833906ea27bc2fa87e906b627343b382468043006455780030b5200bc1798aab00ba391431088d1003a0274408867d1076105c70189571ab637bc61e841f18a22a8c66180350f6e034401b8479042e3c54776801b19b612a421482a70a7a1f2c19c85430eea07d44f78349015201d40108df703d600aa01ac09d0b5200d4408895715461edc28c80d1155a0ef42dd8aa503a6069c19b402f80322abc0018aa312ae1edc28c80bf032616a440880c30a5a182c0258b7514ea00bc409858f13122104314833702a6199402c89d90c9618fc38e82ac805f000c5568aa312ae1214042802f0039012e0018aa30b5214b43db80c31022006455789570a3202fc0c9804b1026163c4c488d1066e0b3c4ec83348097000c4ab8aa3003a2ab42428085005f2a942e98aa9031a1d7c05c802e806f255c3db8519017e204a00ec00312ae00645578aa70df2007455187b70a32064c05f804d14ea00dc41d81a707f6195420e89ed09c60a740b3880102420a8c1718065013500de00c8aaf000600745518aad154e00dc02e804d14ea3c546ad8def1a5a107c227800b046214fc25481490f96139c76c819308d2330c72c894b0bb2012c2d3852d19b23bb472280bb02ae0d243de85470dc237dc27481870dfa1ada032c7c30e4900de4ab8aa30f6e146405f86f9155607cc2b58a3d1012201428781250b8a100c07381e9006d0136001895715461edc28c80bf003a00645578aa70df2069c20e86ad155d012e1de86e6806f0c4c0b2402b9db2061a00ec009082e356c6f78d2d187a107c553844f001608c455283c3095205243e584e71c061dd43fa8e590032000c5518cc3155a0074555805d0a8e391478a8ed90f6e31442d48811018600ac08a801b1dda012a015c459077a00645578aa3032614643db883b154e1be44ab85a90a5a10cc10080490c12034c1bf858709160244200401d8b52169a004c5d91549000e0018aa3003a002400c8aaf02de0a742d28288803b00ac20b8d5b1bde30f420f80030a7e12a4153823115522a8c2348cc3003a01ec3e584e71c061dd43fa8e591db23c5400483cb1d06006455787770ba62aac722805d03ea151c2f286f30e160eb44c4898b07ca0a2c0f5828901260a7417f855f0ae201e433c84a10b9e09fc0d683148057356c6f78c3d083e000c29f84a9054e08c45548aad154611a4661807b0f96139c72c87b71e2a00241e58e8300322abc2ec871f012e0ebc66c89891316314415d805d051619f42e9824b017202dc061860f1c8a37dc38d86e7069213a431f8eed00e500766ad80030a7e2a8c78a8e83003202046ad8def083e000c29f84a9054e08c40a487cb09ce00645538d2d154611a46618f151d06176466c81570f7a1b846fb84e900fa37bc6fb84e91ab61bf42e9876b155639140a8400380120f2c5548019155e2a940158aad000605bc4be8aa30f6e146401b82550cce036405b804d003a207c14e80ab0f2603f44d0898f04d2184431f8113097203dc35c814a806f006455780090056000c0b7897d154e1be407c810113160a7414d866b0be5000e01584171ab637bc61e841f154a0f0c25482a70462380c2a18aa918a219f429984290f961dd43fa8f151d06006472c8ed9006e199c33c80d9016e1a440268aa31dda174c5558e4500ba07d42f28547064e3c04781842713a6000a015c5d915490026004802b03fe356c5568cc3005614fc551846900ca01ec3e58e590012105c7018def083e12a415382310a863c5476c8e8300322abc33e85d31556391402e83490a8e1bcc0fa85e50e160eb41f289ed03d60b846ad8aa9187a31443bb824b0126336433384e1048615cc1488821011d01ee20f84a9085201ec3de4065801200ac5518019155e2a9c1688aa7155e1f544f68061843619ac55386f90d021d3c3a483e70afa0a6c52981a10a5e065c03085150c0e13044c085ef0dba1082004caa900ca002455640659546) (q (ReplayFast.packedGroup 6 0xdc0254043808a010a017c045005d00ce02280328037011400d4049808a012200cc045003100ae022802a800f01140034047808a011a020c045008100fe022803e809b01142588aae806f011401b404b808a1d6a015c6ff12fa00aa01cc0ad002a01ba011c0090045002e005803880130024001403380662aba00dc01b155d01265298aae805700ac5574047858e2aba021c487155d010630d8aae807f078c557403784362aba019c8b7154e294c10585c70c3625f4292802a805b2a9c2bc80d709b100a65528aa70c920432012caa50a5e1f54202836b0c9e1e2a000c001154e1734554400180021734554400180b216a44bc800106f60df417082f905ea2aac39e897900b2294c2d48aa314de29d449e894915521b7c19e8473004e176419c879102fe077c0b689ef027e12c4286803f048a0fec02687e8800325e402c82490b522a8c0128a6f14ea24f44a48aa90dbe176405a818502fe0604398822f067a158c3c882cb067227bc2fb813f032200040b6803f006612c4122866107f6033a000caa90dbe06043c8817f0ac602d402c82330e6206145298aa30dee119c000802d104e13340258057014a12c435d8511005216fa012c979155202d42528059006e16a401282c10ac6039439e8048804b017405a80370466092402c85a905961cf4555804f072e020c250811f050201fc18d804107620d5c00f816901d6010c02381b1004a0324334842e80bb01642d4802d1076154a02ccaaf0c49015e0e4842c80ab2aa411981dc80a314bc4bc86e9110604ac053401f8166007a024c233155600b4024401b955a22dc00180091a3222ec05a82331d06396402882fb00260e6c30a87fb1bde380c20b80550bbe0f5c16d8e43073a31441d8823903aa0a9c6ad823100ae164411784a51a5a0cf419c879108aa04f4776820906be1d843aa85c30f96006a02bcaa51186230402b85c51545015e00180b5046616e40ee8aa680ab0b0415f8003004d004e0098aa508d22a8a009c003016a33b436f8013067a05fc09981031559013606785790eba1c8a009c00300260132029c97d0bd1013600680150ded012e553897904ba03142ac404580061892021c045008606c201bc0370005012631681b2808318b43618160804f18ac5544025804e00940ac811c805b2aac13f804e804302d400482331556020c1cb82e1047e19fc01183d706520082011c17f076d007e16080528017002c153844f1a32075200dc7631bde150c01640199bde380c72c8e4303ea006c3798555003e080c14380230f1a1c2c2f2826b003100de0048aa88033191400c4035907e20ec1eb402d8c8a105c16c81f50bca00da004c02d00120bfc551402d816a2a9c11981dc8057161452a85ea8033396472181e70555002600485cd154d002602a8aaf00322aac51e8aad00120abc209829f0c4d002655685cd00aa2abc00c80b5094a1b640bf85630f2203e419e81df0df215f428e8eed1bde356c2278d2d18a208e4005823104b608bc7218aab1db209242ec83391c0627bc22a854300560d7c0208aa31cb20b640a487cb03ea17941298009155e28f414f81c9010d002674187650e160cac004402b903e0e1c02a8aaf0df200645558a55116e25f42c285eb0e9608cc01640198b9a00ac1cb80b50b3e0f5c11f883f0ad20062016c723060900ae2ec89791076166400cc0b500aa2abc55386f9155a1b6439884a502fe065c2b181f680131e34164802a8007000c55440078246006c3798555003e080c1438023006a1e32001c009000e2ab4190800305521cec1e480f2800f001c55185d3155500260048aa5000e01245578019009600b437c8a53155a000c51e88bb055e0132025c04b000e2aac2e98aa2805b2aac250800305062ab41578583005a111c16983d108ce0d4c1ab84b7045100de385820d00ad00660048aa5154e09540ba8aad0006001c22084e100be089c18481ab035e0f1c13e4009800e2a8c0248aaf083a00640d389ed0a5e019c0048166803301645568003055e0b841c98019006e209202cc0071556174c551402f803639842f286f30de21f9c017404d891203ca017c351005d00ae011802b054900be017804d07d23bb202bce610de209bc017404d85be0132017c7370ab6007c1018287005e3b6431d404b80062ab4157801904e602e4556804b0005013600f80230709012e23380f28093000c3898aad055e000a020c355096900ee08580690b2a12fa01ac70b0bca0aac1b18034807334bc5538225001500de1588716806b02840b98e60805f3c34401402b9e160a32011cf0b1005007e78a829480370d2415a4019816e07ba004c7b70a32255c05f400380062aa40c180070012174c55140099552000c0ba8f15001239146ad8c3d083e314433e8019154e08f455283890952018c3e581f51556001c66d85330dc207ac72680bd082e380c6f78d2d089e002c1188543069202a45578aa9000601745518cc30a321edc76c80f900463a0c00d84fd05ba1bf400f86ef069e0c9c0c080988047161452a897d000e255c464883b0b52112407e85e9026a21ba00dc70b00ad00665518aa9000605d400d8aaf13da006200dcf15198630f45528aab00ba39640048e451ab6107c23c84a900c61f2c0fa85e5082e380c6f78d2d000e2a9c227800b0462150c1a485470f6e14645578c51022a) (ReplayFast.packedGroup 5 0x124016809f005500060018005004e000415f83388003000c0078aa9016a2a9c398804913de003400485a900022a8c55280250a5e004a004c0030012260c0068aa700922aa405a873100321374002800b000602d422a8015002204ec19e400b85fe2a8a004c003002e00345538049155202d4398801909ba033401f862713de003c00280091a32314411c81d51a5a002c4f78459154a14bc1b58aa280173b6400f857b0fd20a4c0df804d022e0f2c3aa852b08c2115400a800b057e015c09d80f48017000c20b8e031a5a314411c800b1bde14f42a18e83155202d40048d190eca330c04585c30089007e001800d154e012455480b50e620064180857f012a189c4f78005107e00d441e866b12ce012c0b88293136e0714410803908ce058413b8aa3050a145c26f8306802f000c5538049001a2aa405a82330e6200641808095000a020c00b84510046058200cc0031552001405a8019002e009a00ccaa70ca62aac02180190a56011c0b340198006003400f8aa508b22a9c0248ed9001e2aa431384171c0634b46288239001637bc0048d1903aa0d54031853d0a86170c776845501fe3a0c4f78005016a1cc40148aa71db2105c7018d2d18a208e40058def0a7a150c329864d0af216142bf8735053619ac6a286470ffe26747818d5b003100a626c801508ce015c0088765052e207c02240158006002412480b5046600540c0807705f203d40dd87fb04250046001846700ae004416d401f8caa2a9a008c03d0389003e0018aa9057202d4398800d000e0ce2006c003030a1b62003caa708be2a9422b865513de2a8c01b852906d5001600285d900762a9a002c00315520b045538011001a00a431384171c0634b46288239001637bc0048d1903aa001c028801f000a1d5429e85431db21a9c00780af1c863a0c6ad87cb03ea0d542e18763040e00ba028caa700770bfc551402980062a9c00082ff1545004e0148050801b000c55380110582003c55580af00020bfc551400780060b04008800f155202d4553873100da01c40098aa9000e00345538aa30f220bfa009caab016202ba003c003155208a402782c102da02d4551833913de00dc09f8007078237ba003c0031ab62aa40048d1918a208e40ea82290582004419c813d06aa018c3e581e509ce016c1248ed91dda003c05a80131a5a08ec0008cc31d0602bc3b287971c860cac01d8006806f2a9c0248aa5006e04e202bc03d0ac5013e00181850db101160018aad049202d46ad84a504760cf43e5879104b63bb4195801880372ab4554801b000601140108aa8808b000c0008aa305fe2a9a00bc0030022005c15f86a8806f))) (q (ReplayFast.packedGroup 2 0x2600180011cb22aa405a8aa70e6201042c2801b00920a3c40f890e800f2aac01080830b520f3c33f803100a602c2002c0031552000400285a91cb22c7417c82e1016a1cc4027803f01fe00441608aab067227bc003881f006500160008e5912fa000c554800105c2396405a8aa70e62013c0208aab0b0a) (q (ReplayFast.packedGroup 1 0x472c800512fa2a9c2c280b50e62006c0248041000e000c0008e59155202d45538731000a161400480a3013e16a430a85250542207c41f801d0481) (ReplayFast.packedGroup 0 0xc0008aa9016a0152000caad00062aa405a8001030a1a0a000c0031552))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900000a00004000000a000000004000020088000000020140040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900000a00004000000a000000004000020088000000020140040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900000a00004000000a000000004000020088000000020140040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 44, 53, 87, 91, 101, 122, 157, 159, 186, 205, 207, 228, 231, 234] 0x4900000a00004000000a000000004000020088000000020140040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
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
