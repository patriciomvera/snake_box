import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14fe9828c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be35c698c7)) (.fork (leaf 0x16224446889) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x104147) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844e899) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1518f2)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde19c31827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63d479873)) (.fork (leaf 0x1622b44682d) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x161ebc576)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842f851) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1cc2a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15229c52889) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2b5)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda1ac3282d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4b81f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1962ac45883) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc56891) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 45 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x159eac292)) (leaf 0x16e2cc53837)) (.fork (leaf 0xfa1742a84d) (leaf 0x7))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61dc39863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x181efc2a8)) (leaf 0x10e1bd)) (.fork (leaf 0xe21a433829) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x18628c41803) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14e86c)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619c31843) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xca58d240))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d62b4558a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba35462855)) (.fork (leaf 0x15e2444788b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 48 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 59 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1546a128e)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a625c49883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b232462889)) (.fork (leaf 0x1021c436851) (leaf 0xb6565234))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63bc7586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde19c23827) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422744a81d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c234467891)) (.fork (leaf 0x2022043e841) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc69873)) (.fork (leaf 0x17e2c4578ab) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x165ec4298)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22c454889) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43284d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1aa34c62895)) (.fork (leaf 0x15a2744888d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e22c457891) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15e6b5294)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2781f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d439865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1887092ac)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x16fed829e)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xca18c22825) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3746689d)) (.fork (leaf 0x17627c4d893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e43b839) (leaf 0xce595242))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x1d62bc5588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1111c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1822844f89d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 49 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1478de)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a22c448889) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a232463889)) (.fork (leaf 0x1021c43786d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1776e75cc)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c66851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123896))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14c8e8)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c32863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722644b889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba344668cb)) (.fork (leaf 0xfa1d432855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622a452889) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2bd)) (leaf 0x2023045e8b1)) (.fork (leaf 0x1da1b43584d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c63867)) (.fork (leaf 0x1be2844f81f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744688b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 46 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(start h 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14a864)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0x6a054))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1111a5) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1857032aa)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e29c4782f) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x16ced229c)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3546689d)) (.fork (leaf 0x1762744d88b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x19e32c6384f)) (.fork (leaf 0x106a0b) (leaf 0x121812))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de39c5786f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1e62d459893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x156ea6290)) (leaf 0x1722dc59837)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023fc7d8ef))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc31853) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1a233c48851)) (.fork (leaf 0x14622c41803) (leaf 0x124898))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x168eca29a)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431823) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a23346284d)) (.fork (leaf 0xee1cc33837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762bc568ab) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1f43684d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2744680d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14b866)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10115f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1d439855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21b435865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b635c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x172ede2a0)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432845) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e26c4581b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x102a03) (leaf 0x122894))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2b45582d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde19c2782f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x14224447889) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x150e9a28c)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be35c69897)) (.fork (leaf 0x16228448889) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c63847)) (.fork (leaf 0x108a0f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1c22844e891) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x176ee65ca)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc3783f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1626bd578)) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842c851) (leaf 0x15222414809))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6985b)) (.fork (leaf 0x13225c4a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10d1cb)) (.fork (leaf 0xf21d432835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da394668ad)) (.fork (leaf 0x1722a453889) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2b9)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4781f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e635c69853)) (.fork (leaf 0x13a2444688b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc56831) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 45 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 50 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(start h 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15aeae292)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1ba1742a84d) (leaf 0x5b036))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1558fa)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239452865)) (.fork (leaf 0x17a2744a81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15224444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x16bed029c)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac31843) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1762744d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c4784f)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x1d62b45588b) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c728a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3544a855)) (.fork (leaf 0x15e27c4888f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1488e0)) (leaf 0x1722dc59897)) (.fork (leaf 0xfa1742d855) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a62cc49883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b234464889)) (.fork (leaf 0xee1d439863) (leaf 0x11b806))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1538f6)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e234467891)) (.fork (leaf 0x20220430841) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14d86a)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619431823) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19631c61883)) (.fork (leaf 0xda1942682d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e25c4781f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c457831) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15eeb6294)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1be17c2d81f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21d439835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15787e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e6354698c3)) (.fork (leaf 0x19623445883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x150870)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1ca19431825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x17627c4d88b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e434839) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ce324638c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b235c698c7)) (.fork (leaf 0x15e27c4780f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 49 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15369f28e)) (leaf 0x16a2944a835)) (.fork (leaf 0xc21742d855) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c63897)) (.fork (leaf 0x16625449883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d232463889)) (.fork (leaf 0x1021c437851) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16629c51883) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1528f4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc33827) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422744a88d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e2344678c9)) (.fork (leaf 0x2022043f879) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1656c3298)) (leaf 0x1722dc4c839)) (.fork (leaf 0xce19431843) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f636c6985b)) (.fork (leaf 0x1422644a889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x63e)) (leaf 0x202304588a1)) (.fork (leaf 0xe21b42682d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c53867)) (.fork (leaf 0x17e27c4d897) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13a2344580d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c457891) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 46 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(finish h)⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15deb4294)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2d81f) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15687c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da39462865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x1922a444809) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14f8ee)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xda19431825) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021e43b875) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ca35462845)) (.fork (leaf 0x1de1bc35867) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4e899) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 49 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x157ea8290)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1ba1742d84d) (leaf 0x5))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1548f8)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219c32829) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c234466891)) (.fork (leaf 0x14624c41803) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1696cb29a)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xd619c31843) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120890))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235462855)) (.fork (leaf 0x10e18d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d459893) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 47 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1616bb574)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1cc32855) (leaf 0x11e88c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21b43582d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14227c4b88f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1b635c69893)) (.fork (leaf 0x15626c45883) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x173ee02a0)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ce1a433863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c22844f891) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b235c63897)) (.fork (leaf 0x1a224447889) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2d459835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15069928c)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a224446889) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10616f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1822844e891) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x176ee62a2)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3785f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1626bd296)) (leaf 0x1822e45b899)) (.fork (leaf 0x1021842e851) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1ea1d439835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1622a453889) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2b7)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3a473867)) (.fork (leaf 0x1be2844f88f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e635c69893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 45 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15a6ad292)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xba1542681d) (leaf 0x87))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa25449815) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15587a)) (leaf 0x1121bd)) (.fork (leaf 0x1d21c434867) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239462865)) (.fork (leaf 0x13a2544681d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1121d1)) (.fork (leaf 0x13224444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14e8ec)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe619c31823) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2744d81b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3446788f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ca31461845)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c728c9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2444788b) (leaf 0x128820))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762d459893) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 60 0 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x148860)) (leaf 0x1722dc598a7)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x153876)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023846c8a1)) (.fork (leaf 0x17a2844e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c234467851)) (.fork (leaf 0x2022043c841) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc5588f) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x165ec4586)) (leaf 0x1822e45a899)) (.fork (leaf 0xd619431843) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d22e454889) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19631461883)) (.fork (leaf 0xfa1b43282d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e27c4b88f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2744888d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc48831) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 51 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15e6b5568)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1be17c2d84f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21d439855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x188f0a2ac)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b635469893)) (.fork (leaf 0x15623445883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1706d929e)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ca19431845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0xced96242))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d62bc5582b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c54869)) (.fork (leaf 0x1c22844f89d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62dc59893) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 49 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x152e9e28e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b232463889)) (.fork (leaf 0x1021c437869) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16629451883) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x152874)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33847) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c2344678c9)) (.fork (leaf 0x2022043f87d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x164ec2298)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619c32863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1b22644b889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1d432835) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722a452889) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2bf)) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b43284d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c53867)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba354698c5)) (.fork (leaf 0x19a2744688b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622bc54831) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 46 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 51 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(start h 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15d6b3294)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2d84f) (leaf 0x79072))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x185703604)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ae35469893)) (.fork (leaf 0x19226444809) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x14f86e)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x107163) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be33c6588f)) (.fork (leaf 0x108177) (leaf 0x121892))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15e27c4788b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x102159) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 49 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1576a7290)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xba16c2681d) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2644a893) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x154878)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32849) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x18622c41803) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x168eca592)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3446684d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x120810))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2b45588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be27c4781f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 47 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1616bb296)) (leaf 0x1722dc5a899)) (.fork (leaf 0x10915f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b23544c859)) (.fork (leaf 0x16e27c4b893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1d439835) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x18c7112ae)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21b43584d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14227c4d897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19623c45883) (leaf 0x12681c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1736df2a0)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x104a07) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622b45282d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16224447889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14785e)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a228448889) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x10a16f) (leaf 0x11a804))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227448821) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1776e72a2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce19c31847) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1be35c6789f)) (.fork (leaf 0x17a2744d895) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021fc2f83f) (leaf 0x123816))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15a2944682d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14c868)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422644b889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21d42a835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22a453889) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2bb)) (leaf 0x2023045e8b9)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15b6af292)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742a81d) (leaf 0x6704e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2744c895) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x184f022aa)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17a2744681d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae354698c3)) (.fork (leaf 0x19224444809) (leaf 0x12589a))) (.fork (.fork (leaf 0x10c153) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x16c6d129c)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x104177) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc558a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c72869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e27c4888f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x112a23)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 48 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1566a5290)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d234464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17def42a6)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422744681d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e234467851)) (.fork (leaf 0x12622c41803) (leaf 0x124818))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc5388f) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1686c929a)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619431843) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x102139) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22e44c889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b42682d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15a2744680d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 47 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15eeb656a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1b235464859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1578fe)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e635469893)) (.fork (leaf 0x13623c45883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1508f0)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1ca1d436865) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0x122814))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1822844f899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c69897)) (.fork (leaf 0x12223c46889) (leaf 0x129822))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x153ea028e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742d84d) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437831) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1662ac51883) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2844e895) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233c64851)) (.fork (leaf 0x2022043f861) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1622bc558a7) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1656c3584)) (leaf 0x1f22e45b839)) (.fork (leaf 0xce19431823) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644a889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1942a835) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1da1c43684d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be27c4d88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2b44688b) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c457831) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 46 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15deb4566)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d84f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d63346584b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1568fc)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16f6d729e)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b62744d81b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43b869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762bc5582b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4e891) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13e23c4580f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 49 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 54 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1498e2)) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0x85))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1cc31853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1816fb2a8)) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xe21a433849) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17a2744a88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e234466891)) (.fork (leaf 0x18624c41803) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1696cb594)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x17627c4e89b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762b4558a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b23544a855)) (.fork (leaf 0x13e2444788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 59 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x161ebc296)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f85d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1cc32835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2b3)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17e2844f897) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b635c69853)) (.fork (leaf 0x19626c45883) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x151872)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1da2c45688d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1822844e899) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3646b897)) (.fork (leaf 0x14224446889) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(start h 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6f650781bd14290dae5eb882886cf09f413643658e721eba1afc901141d0d5e50b8ce914290d165e989a9141d0d0e1cc8a0f17a50cf650f833c8683106c200833f873e0e840f9430d861a27b419eca2303f50cee39c8710866f1ee466587b2820b040c08281f8866b23a45718ab28623269c4d581f6861f25f4613430d985227a40e689ec86170e5c1c981f286130c741584307873a0e6c0f9430586ee0df40fc4303a17a433214ec29d1e310c0614e8f1685ff0a7478a42fd853a3c4a112c2251c5d0bee1128e2c85f3089471542ef844a38a2176c2251c4d08be1178e2085d708bc70f42e9845e387216bc22f1c350b461178e18847708ec70142cf84763802166c23b1bfd0b2e11d8dfc859308ec6fd42c7801637ca162c2611b410b0e1308d9e858309846ce42bf84c2366a15ec22d1afd09261248d6e857709246b6425384a63582131c2531abd08a66a882630452350a15cc2631a7d0ade60f8726856b2f4c159c90315a10ac62098400855f13d4154c7330f6d0a864738ae315690a7e79689051e5d0a7678680011e1d0a5e158828d8e7a20aa143c07900dd0a066018b1e84e30d24021835084b335dc6bc80858c5a0214614423b9bee08046fc422f9c2a1cfc70b422b9c0a31bc70342279c6205c471942259c46081471242219bca378c6348dba81c7038c6e7400b8016377c6e782230016097c1308ddf044236446d08db3001609841168ddf044237846e38dc91b7636bc6cf82711b1d088e6d28c671b4d08866e78d8718ba3622005c281044a09846d1825f1b2a09646c282491aea08ec1118227045608bc110800b21964324682400b8016344a110c2211a4108be1178d2a845708ac69c4227844e3522111c2231ab108ee11d8d66844b098412f822d0492094c6db8db91b4e36846c88d931b1236046b78d61050e08a41128d411a8634f469881011a5d0a1e6a886cb1a990a06130825f045a372c6e68dbb04d636cc6d08d9304e335fc6bb8c571af109ae6dd8da518c2369a131c2631a5a07f46974263844a34c2130cd970406366212fc22d04b2360a116c25f04c208b411482251aa635546a68d411a8634f469880fb1a5d09861298d6284bf09246b8425984b2094c11d8d6484b309246b942539ab6000c6ae42499ad207fc6b5423b844608b46ab4223844e088c6a342278456089c69b422b845e08ac694422f845e08ec86490c71a0508ee0058d10845f088468f422d844608a46a24223844e088c69a42278456089c693422b845608b486390c51a0108b60058d0e8457088468e4229844608946994223844e088c6924227844e08a486290c319fd08a60058d0c844f088468d42258446348c1128227218242fc67d422780163422112c2211a2d088e11182252186430467e42258016342a111cd190443308468a400b983a341a004c0091956002a10fc0091952002a10ec009194e002a10dc009194a002a10bc009193a002a003c0091912002a002c005188e001a102c005188a001a101c0051886001a001c0051882001a000c001187e000a100c001187a000a0ffc0011876000a0fec0011872000a0fdcc23183e30ca0fccc21183a30c20fbcc1f184630ba0f9cc1d184230b20f8cc0f001507be5b9800a83db2dc400541eb96de002a0f4ca910015078e48c800683bb245c00341db922a001a0ecc913000d07364888006838b243c00341bf921a001a0dec90b000d06ee48480068367241c00341b191aa000a0d7c8d30005067e466800a833b231c005419b8ea6001a0ccc751000d065e3a78006832b1d3400341938e96001a0c8c749000d063e3a38006831b1d1400341838e86001a0bec741000d05de387800282bf1c34001415d8e16000a0adc657000d056632a800682af194c00341558ca2001a0a9c64f000d05463268006829f192c003414d8c92001a0a5c647000d05263228006828f183c00141418c1a000a09fc609000d04f630380068273181400341378c06001a097c601000d048e2ff8006823f17f4003411d8bf6001a08dc5f9000d04662fb8006821f16fc001410d8b76000a085c5b9000504262db8002820f16d400141018b62000a07dc5af000503e600385ad000903de00385ab000903ce00385a9000903b600385a7000903ae00385a5000903a600385a30009039600185a10001035e001859f000102de001859d000102d6001859b000102c60018599000102be0018597000102b6004858f001502ae004858d001502a6004858b0015029e2c38008814b161400440a38b060022050c5810011027e2bb8008813b1434004409b8882002204cc30f0009025e1858004812b0c240024091860e0012047c2d100010236167800081170b34000408985960002043c2c30011020e0ae800480e7056c002407182b20012036c157000901ae08d800080d30464000406781620012032c0af0009018e056800480bf02ac002405d8152001202dc0a700090166051800480af02840024055813e0012029c06d0001014602f800480970174002404380b60012017c059000900a602a8004804f014c002402580a20012011c029000100860028025000d007e0028023000d00760028021000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xdce10f8c16859b0dcc61342c186d2309a129c0091835088e0ff8616817b0b3405e8ded1bc61bd46f240bd8c0e0b046e782230582373c30380bd04a637046d482bf0b42096415d82630b660ae469d8c4d1a79088e6dd8dbf0446094a05ecda5017a369a318c2a504e518b67e984dd1fa9188e5ea87ef0acd032606680c903e51856446862b0d650d1648183448c27398c3e28e6488ab11540f9458980121622154c7bd0551184651a8a39186d183e5ab860d964a33b458f45b38b66353a160c2c11bad169e2d390908c13169c84746078582376212cc2591af516862d08d8a8c0b2d1c5924603807201441a545bd863a0c8418a85bd163d1806068859c8bff082c638820e8bfb41ac5ac906c8bf73e041bf8f828b3b07fc1cb859c8bf33acc41f8eb48bef3f4c5128fd481230d24048834a8bdf1f4c0f381fb000a07e22f0cef311823bc22eecec11d663ad464245db9f0226247c144f589ea2d9c61345d786a2312c1a645cf867e14ba2e3cb350b19170e06782728b83101464983fe8b7f2d7c24e8b1e8b7b2d7c61345bb9442287461b45b9885610222dbc16f04f609ba2dac64106d510ce2798167096d0f863b0876503ed0dbe1418268858f10c421982c38c821b7a15ec73d0f5d09ae0b7826884c32d5c1b2425f826a0a3c0d1423b87c22894614422f86de309a116c7750eee07da115c1fd0b8508963b8876903ed038e39a88391059002e11585b5044a08bc1248e1304760b0c15e800b045a097c1308df31bc637d46d2826b01c6369c6f286851af1038e6bf8d9301c6369c6f286bb1b11038e6d08d8f1b3e36d46e380e31bb50af615e8daf058e08846e142c3858e08841618dc71bba002c6fa45b5844e38f2115ce4f1c9a16d41158e3e8b6b092470782eb05f60b3e1138e3a84930b3c2da82c11bba09241618dc88b6b37c41608dd71b9e37bc6f28c6b1bc50b061248dc51b8609ac129c2291b55092611482bd1b6108a616085b50b6e092412985b3045116de12c8d7c8b6b16846c645b39a9a17d46a545b19dfe001c78045af9e76001479e45ad9e920c847a545aba00e2a2c80445a9a0c2136c83145a7a11a2ec484545a5a15a087c85742c5a16a002485b42c3857a36d416285a104be364215ec2c30b4a096415e45a58b42363a2d1c73d115e20c21c5c3bd07162e5a2d0cd870c8636222cfcf7b1f1e3e447c08f831eea325c7b5438d8e7a22bc1c6459d80f601ba2cdc5c90d5d16665ce8b9f138e0ef22cbcbaf0fbe2e722cac9b10a8d164e39987b48b23265461b458f984e25dc4c085e70b1607ec4c68c368b17262c2c5458d964a33bc59044cb883a104c26586b28b1726440fd4587966a2c8a2c2c41b0ae507160ee81c51565160e32e85c90b8516062ad857f8cb619740fb457b92422ccc5914577984e2d7c1b2857711fe15d22bbc49d12ed15d61b281f68ae724d449d84008ae31ecc0c1813f03f515be55a8ce3156d05660a781590dc115b64f38c2883071ebc0c187b28ad7136c13845698c6a07ea2b3cb9719ee2e722b2c06700be08222b1cb2119a62c9a2b0c8b50dbd157e5e98b968abb05bc26381a482fb05f40c887b08ab71b8c28c85558dde07ea2a8c0cf0862100a2a3cbad173d130e25d84c31869150e20d841d0d6914de62c820c8a6304b40e781a88a5b08cc096820e8a5704140fc803701c114a60bf82a504cd149e2a3823704151276499893903ed126e24d849d03f1030e05f80c303e5148e233846503e5148625e84c51869147e61489ed19c627ba28cc6e302961b7a28bc305069514564f48c288a2708d40fc45118e061c1461b450f95ca2b8456f8ae303f61bfc3808c368a1b411c57390488a171f3461b45099666249c59045058412315410645038f06069c63d81a084873acc1218eb489ff187c357438b93920e2a27ecaef15d630da278c66114a913b64238841186d13963db8cb10f6913765198a2d03f513662a783cc89a71c8455d44cf875e2e5a265c62718510db61b68c2688932a0c22444b99cd239f225aceb304723ad2251c75706c912865e989c11202127e50c8cbd142512664f88c28892f286465f8a16892322ec31d87f307e9123648083bc89172b546738ad889131c6c388444991861122243c73915a10abe27982ae890b05240a886e4890341d410d907688ff0a8c133443f92062f4c21f43a9911e0ea223eca7f06ad11e65cd8cdf173d11de2018c9907fd11d67d28fba88e7404c10b901488e32d7c594446ba12e11aa237cc2709e60db210ec21d214111ae10e909e88d32b8456f8c3688932fe460d44478dca32c43734445951e17cc1e244438cb6185a220c72103f510fe1d78a0e87c72f7c1f144358f7e1eda216c7bf0f8630da214ca2f186d087684d821d2139109e39e8ad0881b22ec1fa43bf8be60efa1fec7f70fea07da1facbd507c71cf441443af93860eba1efcbf718350f6e4dd836b17ae06f4417818d03f50f1636f8cc10dc10efe45a865f0dbd0ef63f987f103ed0eee447865f0d5d0ed63ae8b28875f27040fb43a9913a09a20c9c157032607ea1d3c7af199e1ec21d2c6af19821ab21c8c15903f508f6759823d1d690e3e4758bad15610c361868c28871b1fbc5ea88288717271c0fb4389984e0dc4647836c86e30dc461343878862309a1c2c7ef06d50e0e18c831303e50e0627584ed0f5d) (ReplayFast.packedGroup 6 0x309a404c63f105120165ab82bc9007240c5aa8650900308ec0fc47ff8c12168410e85ab059e11ac17d47f9907607ea3ebc83b0cb11f361568c348f8b101464a84008f731e9467287ad984e17a45af830e8f4b309c2f48b5f0c991e8e31082228f37078c50b43918c8228540de83910dc91e6641d8639105d1e4654387908f270cf40fd88f714311e4632085f30dbd1e3e30e82228f13031c20b8404832b2ac40ca8ab88f0f099c63d826c8f071ba465e86e28f03174c37786b48eff1bb431b86e48efb18f4111477989be12da3b7ca690baa18ac44b86ae8ed71dcc1b7475f8e7a19045ef88288e97223c3a547578e7e2b4209bc13d026e1ac2265c41b0dda132a3aac0c1018a07ca173c8ed05ce30a23a9c4c700760d223a8c1f70e8a08aa3a7c73510611d365a48b2d164d1d2e3ac88868e9318d437686ea8e8f172c11547458ed61d9c0fb474382d607ca3a0c2a304e51ca6337864d037615c2393c635108620aa392c44f089a07ca38fc1270286192a38cc12702c2192a389c76d16be2c7a388c75f09111c3e31386ed0d65076655b81d915611c363b188868e1720cc666882e8dfb031c37e462f95c62b940fd45938c5e164a384c1d30072069a383c763166a2ca222ac45308a91c1616c86548e0730a42a0807b07991c06231846103e5073e0e781d303f11bfe04083cc8dfb0a8c141816304e5171e3b185c68df32eb45cc46f78ce2088a198c32f066207ca36ec8fd0cfd1b6e09382068db306c456846d7a05640f217cd0211ffe0be236acfd91fd51b467d78fc88d9b3ebc7e1468b9f0e3e722f7cf5b1ee10b5e7ad8f7685770aec16b45b39d723b32176c2ed1d4516c67468ea28b5f3a3475442d185a239f2024c0491cb516b67218e5a8b53012472a45a79c8639522d2c3830b663aea1c1c2ed0b623a92176c2ed0b5e3a3a176c2d10b5a39fa168c28705da39aa143c04905a2395a113c1ff00260c1c14340498592089c722402b801e00340fe8049070600aa21bca8b086d15e63e581df0bdd110e4e1861d03fe1fa431e8442887b2f9c394443b887a10ea1f5c57907d5095e2bc8256845308a434542638452374c13185a91bd50b2611482c90b4a3752240c4810b4d182624086088d8f411482946c3a086414a35fd04520a11aee82190508d73409c81b46ada04e40d2355cff705fd1aa67e78fe68d4f3f447f246a59f9e3f92351cfa51f791a867be8f928d3f3dfc7c9469d9efe3e5234dc29f1ecd0a7676c829c8d333ac476246979d623b1a349ce851d31002e0058e768d1b002c73a468b9ba60b22114c68b045236b2345cda91b810b1685282c485f7428c16242eba14a42a2167d0a3215102f605e8e5e857302f472e400b817a002c73042498572391a05ec68b059e0bec17580bd04923842345c2b91c95186e15c8e48858b429c162421da13208722d3d0890b4d182684385a68bc3421430445aba1061822240d05d0901168682c85a08603415c18042ffa00a0bfa17ed00305f911ce80084730b564032239c47320310a7e794829e85df3c9c17742e99e4a0ba216bcf2105ad0a76776829c85973ba416542bf9dce0afa15dcee3057516ce75085b19d1616be73d85ad9cce0bb672982d1844e3902164cde904c5089e2d4822705da0b447048de70591089e1138e348b5337442d2cda91b79096669e8258860734ec12c42c586060b142d290b2858b0b1485d4303860616a42d290b08b530b1485c4481890241cc2d490688903120483e45a18b4241c42d490668b43120483d4301860241bc2d490648603120483c42ff85fe16ac80842ff88e6407217ec2fd0b56403a17ec47320350be617c85ab20150be62399016853f0be417e829f1e710bf62d78f4685f316b47aa42ef85de0be414f8f3685f316bc7a242ef8b5a3d4a174c2e905de0a7c79a42ef8b5e3d0a174c5ad1ea10b5e16b82e9053e3cca174c5af1e810b5e2d68f4e853b0a7416b85e11df90b5e2d88f0a85970c0416585e11df50b2e2d88f08857f0bfc15f85e11df10afe2d88f0685770bf415d85e11ded0aee2d88f0485730ae417c80bd1c1a0ba215cc2271c71098e13182ef05ae0b2c7054263844e38da12cc2bf0b42096415d8263057216ca2c8c71d0fce181a2c7c837184e20ec41e88390b1e23e40fd85e712f6162c2c84185830a061c03985168b070f8424e81f70bda160a285ca21143a142c19e4387925224bc490838707fd067e45686e3033e1ec230bc27b026608322c9c1ff0c36185a29bc7bd0b25087e10f8bef182d01be0ff807700dd14b65458a3d08090486100844f02520482288c233025a14dc296450f83fa160a244c20109110b6e56f8ae10a22143a169c00105b6113416943df840205d40a18120801300241ef44ff8cca13fa224c00908911a260ff8442852f0a9414b433b84020cea343c6b119721ada342c26918fa09b20d3c1a518da069a059c20301651a0e00388ce879b0f34614467f8002235a10dc21b16ed19e6002891a8cdf25dc613457d843e15f232cc2030cb119ae4f78c288caf27ac614465580020b4a329c9ed1851182e001860a842f085c54a46519302309a327c979184d19364bd8c268c97080409043cb879630a21e7c3cf18510f461e88c2887ab0f5461443d387a630a2324c2050ea9191e0ff806e8c8b07f4015406180060182303c2010e21))) (q (ReplayFast.packedGroup 6 0x228251dc8b1110d28e63f687eb03ed0f9e7e983e71fa90a365ef828c946f2eec1b94a3591c219fa36acf81192e3e0a17cc6d505f128c649e822c8acb025c2b281f8945f2a0452e8a54945706ac62781a8945320bc664882c942f1da45ab8b248f1f1f7431f878e85672d5415946678cce18743ee89f6941705a40b681f294132d5c1128b1e940b025c0fc491b840e0174106459f8b3e246a0d6c1d30359230e46180088a2708cc2894a03872a150429749fd818e25220c6c79b031a0e421b5c63f0fe60daa4dec9b9137a07da4fbc9bd0c7e088a1cdc39b13eb0b6418988bc8bbb3b0c2ee8e9d1d4d27c63178ad893df2f4c2a349ed83e6030c322426384c621440fd475b8eb6143a301c283034907961a68c8b069507860f081e518690246048860303f1037e4c0903081bb037c06e82068eaf1d5c32549eb99160f424f4c62703f5279e3f789e397ae2e824f0c61f11c207da4ecc8b11051275e56d8ccb15a927565d689b2939f223431586ae9393131c4d049c786da0dc427a890515a126fe3f28bb3174126ce5598cc5157126be3f78bd51741268e1828350934300ec0d14517862e145a4cfc9010cfd2676093828f040d266601b834a932f2d9415a499597a62e824c9c3d107aa01ec16c81f29323105c1cc87c4931f2f545cb41e79cc639940ef81e703f115563768554931b068c03681a493171b8c65d86e69313081c038820a930f0b7c1a8413b8be61b8a092c1250276192a4c2c8c1054a1b92497c6630d65244e09988db806605b40d148d98a7e22923ffc30b10191b1e2a083cc8d5730a45d988da8d3730a446c86568bfb17f482086c7125e1ffa240c5fd0901186e48986aa85f3407c48982f8860317f41804473922611ca181c3030c350aee40b82ba85d3205c17442ef902e0bba12cc8170d3509261818248809309641818048817b0c0c05e42ed860609641764383860609641c145a984b20c0c2d445a584b20c0c2d28ecc85a30c0c12c82d0850f0c0c12c828685930c0c12c82c884430c0c12c82208d27002c34946098bfa18222d0c5fd0b411ae680f86b88d5b407c35642fd92260bf217fc9131ff20bfa4c1d01f2045260680f902492ff199433481f692fb29c41b9497b828a192a4bcc88d12cd05e60d1802f035105d60ba817903e525de32e8771045525d632e87710e8d25ce0bf818103e525be5958b31186d25b607685e50ab525ae0fd862f11f22b5a36cc7eb0fda22bc39e86d903ee1d1408682bc92cf22d43b6888692cb195c670865292c726d44db81f692c32eb45cd495f984e17cc5b2866e92bb3acc1288eb492b70df401b834e92af2d5c5924953980a1a124a8c31b063e07ca4a7c7ef17ae2e5a4a6cbd7129718e450947ad984e2d7c40d87ac929309f4342494782d20dba4a2cc050e25250e6f286f51bc525066d286631b4d24ee3178ab68297288c0a58a14925f1434826492b91d207ea492c2a5017209b21bdc37906f630d2491ca7b14a90bce18282f30599247603e8235041d05462a781509237309c2fd8f8e923320ac66b8828922f031c13e8684922b2ccc593468d975a0ae64708ab080170c0c346800b03ae3942005c2b900150c0e70281351c0d0966181803f04b1244e7fe84251ff524460b7890f89d212da486c6131c7d242e09981a28083031c406402d808200b4322490997aa2e82483c1f7044a19de33b88f38bd608aa3a7c74f15b123c620b840a8ce719cc33b81f6901320fc39e8809044923be6018ba091db047409c86e08203040407d86de8f371b9408d86de837f06fc3cd48e797ae2e6a2e9c6ef0ba61e0465b86b091cb1bc43798c3691c71bb431a86e891b730a4476862b0a29236665c849891af07ec2f3855a91ab309c5af85f3044a1ca2469c6ed0c6a1b92468c4eb096d233e31d8688919b240c56e48cb82f623261558266838b179c2f681fb03ee1c740e248c785ba22f2462cc2716be17cc337482583ee08943958824917b0bd432a4425884a29bc61448b38bce229a454c0330c89229e32083c48e9f06fc568414982921d3a452c5590a5d213e5e7884e91431ef40fd489d941e076c50c814f03f5225e5eb88958c82283a2a4c8d90cfd13462a5857c82a30204429414982a2052437042639d66212475a422989a215242be422184520884131488b9ebe3dd20ebce6303ae3992401c803184d085e2858217186d221619e849f06ae23ec31b81fa910318f40fb487b8e662b640cc87b690eb309c2f98a870e5221c65118637142921ae816903a90c721340fd486191f607ea41bc2bd0e7a20da42ece630fa6399242dcea710b33a2474848578e621edc0cb883290ab1cc441881970f6d05360a681fa90a704cc10348519d66213475a418d905e0634414484f96b600220aac49902aa14520cac8eb16660652326c8dd0cfd0cae195832503e50c3e613864d19ca0c3a423ce630f963992422c639142a056c417484197ae19042da818d105d20fe39e8b57057a20de08e87b6904320dc410474f82b2194a08bc8390e9d0446088811703f120f630381f6904b07dc38a8606904707ec19e88f71435208641e8c36903b3f2c7f0481b81da03a408f8570902f3c6c1738f1c902b2c1457e87b285ef0bdc32a41db984e23dc50c81db0ca11e4e3c9833d14291e4e65f86390f25203620b840090170f8459047b98f72) (q (ReplayFast.packedGroup 6 0xd4262ec03906fa079228bc0390a2d24de06f903e926324c449b81f698b700fc1a44c598eda183a62bcae315711d0e0b987428b6716cc15d4c55807e1aba628c2e506a106ee0dd81dd13ad313615280cf0f0d078e47d89d703c6127a625c4310176100a203c4310176101a624c1f7137a19fa623c3a307fd311661384f306520b02143c9411b9e250c14342c992820b22621cacf1ef13106493892d03ed30fe0428206987b2ccc55c4247860a091c1bd42c992860b2252ccc2914b212623a0c17b0e8127ee19e89fb13fe1e6a61dcb2519e22c8a4f0cc290d36278428f4c3996ae2c8a619c8c110da099a618c70107bd30be3ba860695af2b5c6748ad8985b1794130833703ee18f44764c2b826a04cc558415382a6147a208c42b0822100a612c17302d60cfa611c7210add1d7e45d875e984309ec1354c1f8d6a1acc51e803f0526068a57ac40f15e9307615f8ebd1da1306e239902c98331cf456e405f879a017c1ea4c158f961ec240bcc290c5630520a2c14502410afe40b82be8577205c15d42cb902e0b2a14ec8170539305e5ea8b00982b30a45d9851498272e8c4724a2f8cc228ba608cbb1173d294e52980d5080115ce1ca84130ae5011e06680470c891e4606786630f21303e6138a810e5114e629c857c93c726ec4f14c0d84f61d02605ca690baa1aba5fdc641150e0d122cfcf7b0b3d2fe660389bb172d2fb607280b70be62cfa42ccec10bba17e442c4beb8a9e081a5f4cbb1175e081a5f3cbdf0c7e283a5f1c7330f8e1eda42bc857197e21525eec5f3116a060a3c8c8bb0f212f6e29d857c97a324dc2f8866e979722ec39e8834978f2eb44ca49e993d230a25e2c5c903ed2f0e00281fa978301f40704bbd867a2bdc31c8356977318f436f49e993d20c325dbc3bd175717ac5774af99852287c57c486193e218bc399886115b52e9631788fb15b52e2e13d891a846308dc1188c349713005c008833e970f1dcc13d8abe96fb1f9c3f481f696f7206c3dc4b798e76181a5bbcb57094a2c925bac9c5172d14f65d8853d173927564ea8cad0e1d2ba66018ae8902f3b7c1498edc817b205c05e8b731cb102f605e8e7096e7398c7328c811ca12dc61ca880c96df2b94614862f0c4e0c325b6c27b019e05bc318445f97622eb41e8402988be25ea012c029004a06aa27ac4f509d22b625b5c8c104e52da6320879a85e30bc432a46718ce219d40fb4b67984e013c21882c096c3187c1114a0f941e33cc5084b5d949e0c8420040b383f2144c03f805580b6018c02a80b296b32c9c6688b1e96a3031c14182688ca710743294af1862a2bc25a7cbdb04a52d3613d8268897b12f43bc4b4997aa1f7c08b87f910612cfe11287ae967b17cc5774b3b9162197c372470d980a22c432f870c9673301411688b1165b197c4434b1593820d7a214ca2708512c465ab88a10eba1eea587cb57074d2c3653f8a8b08052c0639e8b5715a12bfe01f822a95fb190457e82db08d229e44c54afd91561bc43744afb8102081a57cc8e90d352bde19e81fb11f62862287c0b50a1d2bd620c8c3495e709f4063826895e3104c2044aef91760af24eac6270dda1ad2495cbad0c5e24ec4ea87211255117622e845f14f92bb654388a695d7083462c820e95d326c440548cb819e232a287c3e10a1d2b9e759824d1d690f4e61483d318b20f5256ac93d127e0ef2562cb5707692afe1348c6304dd202e5d687268d332cd440546978d321a5c7598eb51d56321474e4981927e2c82251cb6509451c9e5cc8cdd173d1ae609583de8d5b2afc234862f158a1c9a30dc61b0d710bfe17f86b885d30bfc35642bf857e0ba240bc0bd1ce51ae64c086b885df2604819429f85de205c14f8f6895a70bbc7b24acf85de3d8a17ecff505f929f60688a7c89f713ec5b58c26938f0e244e343698916309c56c8ad516d224141b44a95802a2a52566c0b5015e24fc5044ac984fa09b24bcc65f12f12b1e13e80c702f61d02463c3250726231a37fcc290a9e1bfa461cb5d118525b6075896c8c9b249c326476b8eda1daa554c9c10db918863f186210ded1c7e0b0871e844f00341134327864e2aa23a3c92d0e8d0e6e230839a8eb717ac3ad496592ca30a2427ca85109d08a6210822882e305c443c82668b5b0c0c2d649f78fba27da561c8c1054a2462560c93f127a07da55ecbd3173d2aee545840906522a1c6134ab388ba117c0f94aaf8fca2e62556c0d308012aae4d48bd312c12aa622e88bc954b3fcc17e4aa38be61eba550c0d30e012a7626b857c84ff09fc13a8c34953707dc11287370fb625d254ac70111792a4e5d68b9e952326a45d98a8f8fbe239a546c9a917ae285253ec0d303e529d6217840894e7031c07049758e3a181a3a3c5eb12e917362f589770e8e17341a449778bd625da538cae311f62b52537c74f03f529ae4d389011469299e1bd835091ab309c46a88c494c7187c34448d591fa235252fc8fb107e07ea52dc8c10f0d116613e820a88af115c22c81f294af171411549f78c4227da526c4310815191e06886468b0307dc46082a5054617ac11281830b01292613d820a87cf186c35642d1850e0b4425c81d71ca101661f385f71851015602a80590415290649f893d1471260e7ee847393063fbc239406380be019c105405b80b6018c1054a3d8d6632b435a48a18f82) (ReplayFast.packedGroup 6 0x12b425284af09622d5c58e8b191612315c13087d3184e2eb462b8bd30edd1f4e33187ef019e333c0528bad1612315c1308c2713522c2458e87ef09d202945d685b711820abc46080cf175a198c25684a5095e2d5c5e98c6118de15543e9861f092218f437489850bca2a2c53f8abb067a2bc43294cd381d603cc391893a8edf16dc460827b07f6271406985470a3a0cfc14681270c96334431580c70cc609ec2db87fd11821dbc43d855519961a1c1f78c5a99a3084c1064261963a2d5c2f985b71182060c1308555093a051c3744c5791d2315a33fc8e111fe19fa667c4f3184e333c5ab890314d632841de4ccf927224cc1de4cad9926322e57c89e898d3238428a42af81d603cc157819112751f4e5ab8c411582331c2128413102513a627484eb0fde033c3318b57091a23042db468d96161a3411247cb8f961f4c0fd448d984e12340af8bec8053049c0144b8991c21a6a554c8e1155128be149888f18f925de2f581f6928303dc07985550dd232cc46948d59d66093475a481395f2324c4f487578aaa25b42f286d3997a1ba22f1cac10a9729fc52a44bd8bc608b452b81f6891718bc56d848b11f21cd40fd448d984e2a1c2f986df028e08c624e82308703049c325437997be0aca097c1390d6a046409787b28273046c09c87b2868b0cf44f9430d980624d451740a5814a0de4258827b04d109c6343803f028108c661385f3150e146446a414184a2322c359412986b6100a052c9a9014a2ecc5c48b5704e205040948a7d00020c3458c8230861b2e240528bb317a62e7a118cc2717a6240c5cd8ca116f905061388c27014a2ecc5c484ad09622d5c6568bd3150e240c58c8b9b068a328433786d316fa05041184271971202945d9830d025212c425784ad094a243c0528b8904e10d663ef8bd517350c3653e8001095e12b4252866317a6110c5cd8b9f044a2df458c85cd07de0d62138c62b1766198c25684a5095e12c45ab8cad17a62c6458d8b9b04622df42e689770b8a10942098c93061908c600089010eae29f2052c9a9014905062748c270be612c40a081210e7e0e0458d8726828313a461380cf09d617cc3318b5714fa000454383c50efe18f459f88d5163212740af8b98814b0de42db88c1094a12b40998bad04f6031c3318b89095e12c45ab8cad17a62c6458d8b9b19460a3413b82a3014a21d443d83ef18c215542e6827114d223cc2ec81410c4e12340fb40a596ae0de42db88c117a612942568133171232b458c8b1b19462eb45cd8c03014a09ec0638663095e12c4151887510f6318425e8555199602140a08207046223cc634448d83f617941b2427186a209c41bb85130c2e15142a58940851b2f4c5fd8641184e0a34219881315de2b442f5848c9997332c53485d9947a1ad42ec81a29997307c2128cc798be1022651c4e909d621d25c4cccb06f212b425284b116ae331c6108bd30a3a2e246518a7c998f0de46678c20994704a4325847b0e7e328c56c4c6f84021ce46638a7c928312f4277894118dd333e66584ad094a12bc2588b5717a6333a634c4ad095e2d5c3a381f704021ce453e82f715a123ce4d489010c990d66000865516fa08941ac8c6911e5333e0998ca719462b5c56d873f120a192c32a8a7c99970de461084e9184e1e4213bc277053209ba652cca503ed331e56889050ca933164568c36998723045764cc195ea30d41a8809b081532ee4818cba86c300cc3228361069932ee5438c718c822f7c50745ab8b5611aa637caf506a12506277837a8edf18ac3b78ca903450de64d4837885a339e44a082d08bfb31c42fe468b98de1a2a351cc6f0d4511d663784748093250402442ed928239e41764383928239e41c145a9928216a22d2c9411cf21692110c941044112e673c84b88d2739e4349400b9cf2002c7428e9a843b31c410e446b98e211aa65bcc6f1f4132d673c8e828f1739e474045ff98de3e8a1bcc7ef180a2eb45e98ba0851700fc3c581a28463152c2a2828b0a8a152c1bc823106f50a2e1a8840f15ea08c6118828b0bfd11c63b68b33180a24842384caf950e2352656cbd30a8d32ae1168b2898ab32a462a8350995329a42ec86ae990b24d46424ca7826614fc23d4c8d911a18546468686994b1cec5684ca1984e2a1c2f6866e993f2f7c64ec90315b5326e5f08a0e98cb1004632840898ab109462a4c998862033c1ff4c978e66066c56b4c938e662b9456b40cd819a0cfa533caf514cd1fe641c87f8805700cc0154c918c56223432f85550d6e1854646c03f191710941a44c898252192a643cbdf1601033601980cd0055011e0198046918b2a1c46240c981920ffa642ca5d181219b44914c83981219b44434c818cbe2a1c3bf88d68ea7106c3a94c7f896a3a7263ec12d145601cc106415d82ba2ac263dcc7717d131e659a87631641268626d8b35134131de5d68081185131d62f985190e512fae26d8b20955f2ebc5574a0599220d1a095c12b17d502665998b2081072a0409d40658132020c0fc404b80ca012c5024c7380e6083a52cc8eb14b11b567b586d51ed931c68498be1212931be7cb8c6f1f2e26b47cc4c6f98520e647cc4c6b980a2e72128c6b3195e1ada126c251049a07e2634c5cb020e03ec57f84d50699319e063841b0801318607b80ed11f618bc4eb46958dc61a541154c5f86b6)))) (q (q (ReplayFast.packedGroup 6 0x22644be4cf592a222a2679c225093a2c8a677c30511b9334e45d8cd299db17943744c1b826a2ada065cc1b0bf900ae065802a99c3074c030414d8eda22bc39e814c86b32ecc1ac4bc7966630e24b5ca0b04d115de5848ce10aed23e66dd8e3f1b9e250c168424395c623e456d423f92da07ea11ec315047a090c11f8bc6848303e407680f712d508fe7598eb5048208fc1824ceb981233a649a8b1e99cf0bbc81f4ce3807e1aba38ac7db0e291a2e7ab8c271eda17ec3454ce1984e089447f895e99bf179c4c5412382461aba66ec315184d336e063836e99af30145ab876d0c19334e39b8bec99a30ef40ce8224999f118c2308c84994f089430642cb9daa0b2a484c4191211126e225849b194d1f4e01d87d2999b39b43c5435586aa0d22665c225164932f626d8b2499670ddc4c34ca3824e25ea18cc0d3063115e62bc8e64990b29f41344c6f9f1632da301c03b0c0531b65ea83bd0acd0d561aa834686c3302458f431986320d8262fcb2319aa2c9a104c20918da082a61eca7d024e29ba616c4b91d252f1e57a88dc928312e42d845e18db22c7a235c63512810c0618085e108d52ee67b08f7496c3187c585c5e50aeb08942ba4b099266127439c8b3e960f3e2c65b8fb2957723ac61e4a6f84f6058c5154a6789ae30d2489c27b1225295e5ea8ad5137f2eb45d042bf9da20afa4b3c03906fa0d32176cdbb1b9e250c17645458a8a08dc30b44d192ce2bd42684985862a2bd41bd834e92cf0c54533494b920a0dc2484c29117b523d653e827291bb0d44627834e91af14d41bd48cf90f629ba256c27b0959232606788c88e5f09ec55f4707980a1c1a38ac73b12e908ae33881f70bda08aa322c7150e5e30ba31dc0310c89188605c827d0c61141e0fb85018c7a188221dc5e50d961b3c31d40a3984e08c42f98a87177102766028bd3137d026e051809d06b6026c28084370876141a345c5ef0d15228e46e899e913f0f8c43ac63910ab2f7c52f8b008ff703a419e863708f91f4e20d83488f27100c23b86528f0b1274650476f916e094a38cc42514d2317c146470d877a233a37bc2a5019e099a36ec3fd12cd17462e886ef0d0d152647a85488d1b1fbc38646898fe21cdc303463b867a0d5a2e6c8fb093d17162aa86868963288c4a544af8fda12ba15bcccd056d06460fd862f032215ba252ce51094902964d480a48247048c35940a5814a12c42e18c21175a30145eb8ba08b871fbc13d82688b070a3423b88168b03109452e84008ad31da439b89748a87240c64344af8c7e2d82256c2ab0b8512962d4858089170cf4313851e855f26943c9428d884a29742014261853209ca109c8e10db9051e47086dc814b198c0a380a504f6034c1f784a5095e168c58c8b1b0b9a2aac2d18b19180a12b4258851d067e16dc100812707021d7c535821303ee110c10642318462309a0e1cc27197506d630f863d0ded05de31e89ab0d1102960a380a5175a06d45e981c30d1a2d5c2db88c104c22c1c62b828d014a2eb41308b0718ae2c6434685b71182051c0da8bd30386033c06980d1018e198c25684af16ae26a4535887519460abc6378176851b103442a88370ad109860a385a283872c6c3b8876912c62e820dac68d028e2f540da8b191636160c0da8b1b16321a340678b57094a12b425784b111a213cc6138bd504c20adc2aa8663172216dc33f88c103860a3438c8cb314fa238c3748655091618ec2a1458392c226dc4da8b57094a12b425784b111a213cc61382b704c2033c33185b71182070c1468719196629f447186550916150e4828a57194906d634680cf16ae129425684af096223442798c2704f62f5413082b70aaa034c5d681470cc624244d889b7136a16dc46081c3036a0a3438c8a8b196629f420488e30caa122c4828ad1194a1cec49c85c50b06150c11581a913a22c2c615468d828e30142d1464b9666248459445a393522f1a0a6c8550b461d3c0a688288b0312e448682d089d32a24129443d934a321215bc0ed01ee122a146c8d311ad098607580f30915067630f88ce828f333c3f780cf0cc62d5c2db88c1091a098466784a5028e0fbc3f780cf095e198c27480c701a616dc13d828d0b9a23044e280a5095a12c45ab8bd3192629ac3ef8c610aaa1dbc5fb8bef160e1604430862704e2324c5e9888510c20cf465e8a790cb206742348ad70ade057c09a8785056e10f444f45818bca1b4c616443d887a228a146c0a5095a12c458d8581138a2f4c5358547044a147419f8491024e33443254147999e1fbc067866316ae16dc460848d1352051c3f785b71182098406780d301a2031c2748663095a12942578b5717a6324c5358c6118de05dc14645818fd218ac5d684a5095e2c2c3468c5719a61fec2aa827082ef1554460827b095a129425784b116ae05f431e817714fe26120bbc61f0c7a332c37481270bca07cc19e817682fb23040fb85810bd61b4a0bbc2f7093d051e3f785b71182098466780cf014a2eb43318b57161605dc3b88c5712c6051c0528bad09d22c2c62b87ef0b6e098406980d1019e031c33184ad094a12bc25888c104f62d5c5e98c9314d61554112861f092218f437489850f3e29fc5688ccb05ee1f4a0a3cc270be619fc11281470dd21bbc376855502fa24ea3e9c12703e5098666787ef019e13a40528bad0cc6) (q (ReplayFast.packedGroup 6 0x29fc2f1877f12da1ce43178ad68d830e5415846b592f222d42808c0917e62ffc35a8615083a33f461388c50be62c2235ac6c90d8213f450f83568463309c118873917d9182e5df8af88bc3033c318414d96ae026c5ef876d115e20fc0a6887f0bc1174e59988eb1561026e04d816304f60724137458384f609ba2bacc2712061e1228ecb57163e2ddc190834888fb19045ef88d30dca1e6c3178ad715b61cd4224c8fb0aa910ee1ca8413198d0f0e7df8fca87832304084417d8a221504059410984f609ba04dcb5702120a0c06382690ee605f45ab809b02120a0c06382690ee61834601816d02d20cfc20d835482fb2aac0be4379882e0c2c3e243558f8a2d74462409b8212031c01d841b01362d5c39e8379184e10c418a835509b6100c6018a57164d026e084841b018e0a0c5ab82690ee60d14601809b06420c54462409b8136100a1a2c5bd197a1f4a084c109068a1dc45558d04868b2d5c555817c842f21ec42a419f8c6e19620beccfb176d05de2f583bc82132f4c5ab817704f605f462680cf0e5e1e1c3b9873d1182042443d887482fb174c13d8a6917a610ec67b81e309e21ba40be874704f6034c0cf8a690aea18f4531861f170a1e041a2419f8c1a2e4c40386ad040229f419f8bd30e8e18345c988070d5a1ce45688b8114d22ccc4758bc718560c8417b851b040e02143c0834482fb1e1c13488c10ee605a40b6887b0ab6183419f85550bca2e043e281fb067a27a41e086370c4e19641e1889e82ef2f4c5ab819f17a62d5c5f88809189a33dc0f18443062a1b4c5f78bf709fa1e7410b84430da61e745f78bf7172609ec2c88b57192603443318bd3101231340f1817700021284505833d04de179440b417796ae324c069866317a6202462681e309fa2fc467b8977088618ac5d981f702fa17ac137855b02d222b419f879f15ae2b6c4138447151627e43298176842f1e1c5a48582833f09ec35a8c4d033e2d5c35a8c4d19ee0c545e981e304f61dcc3b4826f04d223043318bad192611f42ad89770bca204c4308885083a080c54588dd08120c1428e8c7c833f1e3c5ab86b5189a2f4c6018c3b14fe198465e88a30cc21fec53f8b5717a6112452e8cf7062a078c1f888dd06aa324c5958b3110c20dfc3ca803f0aaa179456b860b033e2b8410b48a38f0e230443d88a28f1f23cc5e981e317f61cf43c78c1691e71e1c13488c102d205b443d833f0b822a2c4388854913f08e410548078c7a298a1a2c8eb19260d122e9ca6911e62f4c5d9862b12fa078c2218747194e15d43568b7d0dd22fdc39c8607104a174c27e81fb067a1acc31b88070cb11ad65e986b50e7a0de4067872f184e1e1c3b9816902da10c4460833f10f6170444f8ad505012d26221859111c215fc0be48179182156a3cfcadf08d216ec532851e8b231ce42c8479d962e29ac11246d396ae20246268bd317e233dc221831503c62ecc5d087e70da62d5c5e9844303c61dcc112890115a21ccc3cf879d0ab6198c13d82688da732f458f86d317a6198c40b86ed0dde218240bc3150c561ff413846d38f0e160c46081af10f615fc2aa817c8b07160c40b809a8ab71554369855a90132f4c35a873d19f61f7c067874f0f0e23044048b4897e32ecc6018ba10fd21f9c2f148538a7e214a451c96d11091ba63a386630cb61e1c2ba86ad11821ce41b28bf115ad1ab662088a303ed15d63b48c411146089221dc74717be1cf467d8b01117619040f18ad71056325c356865b087615d2356c5551176190453486e50dd22a2453c89f90bca07ec31388eb0d5a2eec4f944b9897216ba67ec3150aa12fc63db819908751fee07987fa902b0a943c3447d94fe19843fd847d12da18f444281fb0bc62b045ec8bc90a922fc411281f7187617ac40a86e303da23923c7c641184e0c54480890515ae198c45d878f04f6324c2aa84470dd22a2c5448a7913f217d42f2837103f6080c313865910860c14234851114da2eec5b74977862a0e542098af10137026c46e478f91761e3c1128b3f19fa25da23eca7f08fa111c50f85548f2b1ce43998a7f03c622142aa85e512da111c3ce87950c7a30ec68384db06fe0d2401f860a8d6b32ec5ef873d160222ec3208c2703c62b5c415827b192e1ad42aa86411176198c37484470bca2a2c53f8a8914f227e40fd86ad0c4e29b40ab851e8d6b09a43b9816902da2bbc41f8855067e10ec1c887fb052f2a2c2e04157872a2bc2084cbd315a229a44798787157e230414b877307ea0dac59f887b1a0a297c2e581090c4e055c35a4ba997de2ea45cf44f1980624a453f84f09a132f7c39e88bb0c821d3c27e86e48dc3179437044fd8de21554379873309fa2b5a67bcbd3184e231448185f3150e0acc32787330e7206ec2aa8cf69a0f309c24e88c48bc7297433085e29a0b33ec1de4d03984e24d4462482d8ff220b25bbc4db16ed340649e8a6a99ff2f244b74cfd97be190445d87db179621ec41d885499f72f7c4808b0099ef24cc24e8aff8afe25d631e84468cf323ec4748678918b309c48188c482ef18ac0bb897501ca33da4bac22512ea2bfa67bccf714d525d639c897495ff08945ab857f03ee17ac67b8c3915fe136c1aa8c271206328267bc3211582102248ccbdf0c8222ec39e8918996f3e3465b4b37941618c240bc41d0826205a4becbef166e) (ReplayFast.packedGroup 6 0xdea12cc0f301d227a2124c665095d077e09681df145508f62bc8e62846f05a465141b597ae23ba0c8ce630f9639920c3c33f0b8104a66018ad513c5032e28585e50f65001e003809b17a6151c4b084fd20aa1ad483f83151fd2138c27b84f90bee2d5c0a680cb000e0d62065c27b01963d5c7648e3f049202f400584f91ca239646268dcf0442169c30a8e970d2e09642fd8e891d223ab42ee82cb159e1a7c27184f7047a124c2418b57018e034447c85af1d7a0afc7af859f0bfe04a45058001176d04a613d831509c613dc2fd8277070229f445e8fbf07260fbc3528fa911ba19341b18fcb1eda3f847ba8aa518de186c7d98fc71fba11cc17785fd205a40a426a81b481971e1c13488c1053204a47df8f571d9238fc12480bd1ca239646268dcf0442169c30a8e971d123a4475685dd05962b3c13d823d0bee36ec47c89430b5e3af415f8f5f0b3e06447ab8e3f049202f40058e590442169c30a8e970d2e09642fd8e891d223ab42ee82cb159e1a7c2ff86a5047a3fa426a8c4f09ae061c0c59029130a398c1f382370706083c10685b307920b5c7d48c6f0c9a0f0c0654191836a2f4c39e8aef107e1fcc3f887b70bd607dc48084a114d612c450f8b03032106d62a284d08253106c09488dc829b120c35a849309f22d5c39e81b50e7a034445d82bd06d61d7c2f587f103ee00040a68a7c836b1e1c46082bd107e1edc39e836b17a61d7c32085eb0fe220ac0fb8197067a12820a6ca0b0701001e27e809b000e120c18a868d091e124c27184f70d4605b40b48a7d067e173c3c387c50a6a2e4c57a82990ebd001e04d848309fa0c5434686b5091e124c27c84e309ee2d5c5bb814d063215a44ab8b2b16621a8c0b48a7d036a0cfc2e7878707fe2ec429a88c1151633040038bdf17420af43f880090bd616ec4f046a384f61a8a35ac7710ee6124c241827b070209a453e800119a11a8e1c08c848d1b0e7c45e466983f60cf432c44fd89fa300a25ec669015e12f233cc0d7015e1c32322c0131861113e447868c85d71f84322429f889e1ae214ec29d053d096614e8258843b087417542cf843a0b3a2ffc5ff0d4519ae2ff8fb88c9b17fc7db40bd817a32d230ace6f0f15182e60286dc8bc32b0448345a596fa2092186c9b10619051e4d381468517136c145459597a2309a287c0af0a1d15c60088a948ad3135c48445438fb615a2226c44d118d14764da864c89ff1fac39d871080cb019c03240cb9fc23ecc5528fc701be3f7406544fd89fa2d5c58f8a56863305b418c44fd8ee6026c24184fd09260c5413d838104d229f406983fb152913f65e98c030b2900ae0b6802a892f051460d897a891b1fb431f88af07c510f639d812e887701dc103421797be085a1b0c395082e1f12097c64113b1026e04d8c05025e316404d412f825e2f4c04d8c050a8d011e18f804686ab18fc3d143459162320215dca6d146d09c60b18c0c84b7169415d41cb862a106c625416594d608b2023c165008d0706448888908d106e66048935163d04be2a1809b04b62d5c3b68b1f164604bc0dc81cb0382197c60484db034e309c18a88af068a09c419c835484b7096c613854286ab100c204839f1879096e2a1809b0cbe096c1908355013630121aac413083a2d5c09781b90396070404d876d16ee255c0d38339115e1cf46438ad7120a2a5c1b884311025096e19088dd06b6096c09781b9080610241cf8c3c869b1f644434345915e321c4a58271951610c423e425b96ae04bc0e0809b0eda302461d8a471662096c2568d0884b72f643b7412f81362d5c3b6812f180a0d12097c09b025e2f4c6028546846331541a641b5883a0d24019833f0b0105f67df8fc6829b0c5421d4137867a18bc33c81fa825f026c32f812e814722d4051412f81362d5c138816902da099419f813701360534138835502fa05b40b4833f04ca1db45ab8315086229342c085c108263024566836116ee24f44b3876d116a04bc0da413784b621dc613843d0b822a2c481876d192604dc19087ad067a125a09bc5c11516309c48185810d8204dc118425b8136309c21e85c11516240c3b68b57163e16f42b98581046204de61380e901da17a4327857110be04da118ccad175906d664986d2825f2d84097417d96ae22d40da88b502da05a419f826504b608c445a876d16ae302452e843d14fe2ddc2de8c270efe25b44b3817c84631704545896d0efe1db45ab831512ee160411884db09aa2ddc43487808463259c0be41b5891a06d4118417d99261b4c0fd800502f90d56138816d02d20cfc04d826516ae19ac35a809b16ae25e445a850118122fcc5ff8355046225dc20e86150c1613f2138c14d01361db45ab878510da219443f8b770b7a19ac13d85e1091a09c404d876d0f0a21fc5bb8b5710da0534335827b0bc212342de896710ca297453f86c909fe25b401f851d1926104c369427192ee259c64986e9067a1b4c65c841d04e22374376855506fe18bc33c466b81361db443f85bd16ee2d5c58f886d0c561f8c3f08c8d158216fc09c8c270f1e033c38c86c1139e041c0fb81af0cd60cf436281828f1f25dc649860b19211e1604d8c050b451e0664986e9067a1c3c409851f0c5e2ec4042856f0eaf04d410346e981da1d5a369c33d0a3e322c0428627176229240fd80050a251b265ab88b51812))) (q (q (ReplayFast.packedGroup 6 0x237e46f899e867717dc7d542f18fea0cea16ac2d505e1175e53f835e8463175c118405d80fe01741044517898e006400d8516920f0a3c57d41e18e1207e2030c1e100c123e61e68349010a338a479cbaf13762652314c7390c51235609381cb0419231e03f806307ad21663b9806796ae30ea02ecc2900ce27ac02e43cf9d223ab442c42b796ca0ada02ec06700ba0f3a462c66307fd1e365458a7f080917562ea8b450f19228e45888408c672a1c31b8a1a844718cc111489f8fde263a443c7ef172d21d618281e490c3300c4dd855e89e329844dd84f090ab2f4c5fc48339206326a413cc2712062a1c3374825872a2dd240fcbd50c6a20d2152c2a50f0d205e263891090132f94320880890272a2c218877e8c4325cc310480f988228d40fb474b8e86131c25b407d865201f46028bd313522eb45cf46ad916a1d2a2c4c3110d59152e4d2854a80fb01f422884f302f612fc25b4557885e155c2c44795920a25c4160446f9202286a064c33f01910d36458834c80fb01f4237478b97a62e7a237cc050f690eee215840a86ff11d4352424596860aea03ec07d048a197c44785d1150e2cd41dd878a848b0dfc4d2807d0cbe223c2e88a7f166a09121bfcb3500fa197c219846508ce1e5444785d105361e2c5458a7d08061704265833f026e01341bf846e8f170a6c19e83570c6e1e2a3cacb350775091614d888517a5072e1bb837d048901f603e84f3166a29fc4d2879480fb204c40781cb166a106c03e8a8b018e100a409c80f09e62cd420d867d08062a2c3ca480f8746319a404c79b0721201e512849e8f9b1d54200429b8e422b942b7424b85361f32122c24b048901f6458807c8ff726945da8a2114b11f6e5ef84b08f171f4c5d643bb87761c6c447865f0ba21e2c2b789cd13aa18ba2e6c33d0b9a07ea1ddc88f0cbe174418885c90d0e1bb431787db136627444e583ba8fb7274c4e683ba8fa718bc55b8c5708811e2e62b878b0e422b9455b478b8cbe17140fd85c913aa0c444e5878a8b8b223c2e240558a2601540fc47d1911e2cb23e4c17b096d0116022836c8f8f2cd455847b5935227ba340ca8b08620632283c68113ed093e18885068497093c12581f88f67148c25b47ad98122b0452a47a58b920eea3d1c37f026d1e7e2e486868f3b10bc201479597be32ec27f86411162283c1af89050ce22d9c03ec6410f362f7c438879480ab01f402a47958c5e308c1c8419b831e066c415478f8bea013c36f4433898e10ca3c5c71b15611e1645882c28a0b08cc28240c9886203223c0ca8b1109141609885048d0708e4341475392422ccc655472390922f0c126443d97be10f2003c007135115164348867163d0f0e07587230a8908ae458822a800f1b14003414d80c607e2003c9a9000e3014405409b8fde2f546354007829a0f0c04d84eb000e26a21e1c14d02c6232413d809b09f2309c5d689a90786239c1de826f0bda1d4a04dc9a9013517e67c785fe85db36ec6e782ed128617e23b7c921122917e62d985f9048d1d4e4608aec8137029404d45db8bb63d5a0b8c0cf055605c23a7c851047b257411e46e9883631920a6c14d135113ee13d8cce8307080453e414d829a029404d414d8d8a202c6028bad11ce2f5c5d480a509f6060c0a68c268a171ba40fd418397ee1fbc3f887f317ae1e441e18787077a089467988c10be22cac59f87b30306207c2858a1319ca2a32396c6270cd10fbe18583ee8e330cf43e885ba8d1b22bc3b686dc864b0c943464711851e242a386c27b157d0b16131800311a9087610e82c4827f309c3d285e9027d1b764468c828da71d1441b45dd8bba18ba364ca8708f91b1605280068d73309c4818a8712bd1ad62f985188d4703ac37442fd9fba0bf22c1c2a30b0502ee05d8a4c8ccb05bc5a8465995a63de20a9c153105519560b78af28c531d1441e461b997e20ca2fecc73034117763138a2313e500a60b58028827f04fc3da45cf82de308463181088b3f23844cf4579863a1d4a2a2c7d90ff2203a187c81b061d0e3645a838d0e7a20dc5ea8635119d147e39e874e85f72f4c64e42cf859e0bea15bc73d05ad090615b824089fb29f413844f7992629fc56b86e90efe18ba271ca7f08f904e609c81fa89af1ba464544938f8e1f2461b42138926147a003c213000e335a115c641150e040411544d199ca12c2249cbb1187d0e1e31486390cb1084e04d8b57000e084c601838709a2135c27b80d301a21c0413d8c8f09c605a4249838089ef32ec61344e381a20f9c53e832b0ca9135e13d8b3304d21dcc59144d18642248461384d101a60344380868d14fa0804620861f0cf113464908c271176249c4968b17064209ec320826902d20f9c1ff85711516282c1e281ff0bca07dc39b8b93107a2a3438b833c870f033c599827b0e5e1dcc0b483e7070e2c8a257c315149912b67c7864c891f3efc3664483872a0fbe2098c6487cf0e7c1d08a7d12d5001e0038cbb184d001e109800718090f262a080810415084e1098b57122a1834496892719a1084e1098bad13cd0f0e4998aa884272d5c0038c27175a2f5c5d087f10fe6127458f82130ee60ef439781090216330a1c1c7eb0e2e1cb461743638be622ec576435982c6042218cc16309590b5e5ef890315a1096e7e68fe0848f3a241c185b318fe096a122c247048a) (ReplayFast.packedGroup 6 0x115e602897888ab281c50086e4869f18f4372422985be2372098cbd911722d4c274406586ee0df4059405f81a2019406984550e4a30145e9845713862704116805f05661ce42ec405f84ba19f403280d3019e185c22b8455180a316461389a9185227044e1822d138a0c54209877d184e26a461489c515e22a2c18a841314ea0b9411489c1138608b45e98c050fde14f402f897905ca04c40e5834f021a1e12098c20d08da04c44d1477d875e0ff42a7843d0efa301426d8b028efb261c0d583b888af115c602889e8d0f2d5c649461780ca034c22a8c0508ae21543fa87f7158211ea2ecc49d146d06e65aa81b8859b309c18a82cc811b1d8c3e84023811a008c0f9447b8eda0d465ab8b1e80cb019418a80650642309c18e8c050eda28da1a7c2e506a2259c2ec402f805e0d3a097c9c30ef901963b6812f0356099433e825d180a28ec614841305ca153c6028865111e185c26a813302f211ec03283d517a620920a0c995028114062268a7c897f12fc05284b6825f02740998bd3025e033c0698b4304ca19f412e88590a7e08e410380851352067c2808b57116a1a8c64985cc8a03051451a419f8dda288c0cf412f8d0e2f5c3ec888d04ca1404097873f191229f400088308d0f301412e8b430a7e04cc103808510b222c406780d3018e099433e86870cfa2952343c64113522f5c34389a901d91a1e343873f19120cfc3f788a3031a15545458409083a2d22343c641116204bc4158865109a21240fd855b0aaa046434340ed81ee03b407c8bdf0b992d2626a8c1e968b19f46048a55934a29525a1cc050f6917266548c0b034506b601c81ac8087172401f81a2804b00941c480510085295652e8a7f090e29525a0ca8b0c822cea497c62b125d1b8e22d890e82732f7409c413d8a321b8c09e81fa86470b7c1a7417382e60c8c45447c18bca1f0419b4557854e13bc2ab4b3f9352264461443878ff20cf41c381fa96732304155883e965b18e45118a1a8baf19045ef85d6964f2b3c6134b098c8229fc458867b0dc928ee3f78a3a8f3b0c543ce4b0396ae2c9257dc403151631c2567cb55093a2c8a144c2890af92ac60b68b5084872d54121490f898e243a554c3e30c722f7c39e8857106e07ec31788fb15b9243e18b890e953f02044844a95975e1e523a5c31d0e9529b618e8c6694d709ec1394a6388ce0cfa389cc090e252966171823b0795220e44188790f29295e1de8bd7031922965d88bad114a0e5461442f385e607e2526cb5705512926505836e85f72d5417d4a3f9182190436f4a3796aa2c7a51ac33f11b1123e5e98abd19b22e5a239c473091e3f7a080c6410201134631c8a2317ae26a42688a8c937f2f5c4df41479266051a4dfc9a9137d28be3b68066944b1d7403349f984f609ca1b9ca6917762d044488372935717cc5b28364932b00fc35b4151851e05424b4c3af0abd247613e891c82b7056c0a7882a917b194c1738348913730a407480f3067a26a432b48598a7e185a396c0f701d203cc39647518cc229fc223467583ee17ac3a843b9929619d20f0c88d03c10ede1dc83b68c5302c431445e3934a178a418c7ef1671200622d8800878703e41e141b5937606d225ec0b5097906ae3f281aa8aeb02bc2ba47fb82de2162219c31708650d564d583548d1b1f64346425981ee096204ec9a901391e565ce8cf917310c4e190896885a70c4c16942f18ece0bc230dc61b10611d4e3fd8c288e472a2c3ca424591360912230c84d0e450c962308324849326ac124450193561402322c00f0c8914b6212852c80b301647e94679863a120a267c0b501ca2f4c26741e7804200740f3422b845607da2c3c75d0b0d176626d8b2085271acc14985d88c972d54325461f97622ebc63b899c8c3b2d543a94487890e293c525855f15a90e2e5ea838a8c3318bc0fd88fb13ad088e30c8222890f187449a8c2707f628fc52583210cf22b041008a7d13ee22f417b861f171a121a30fca4b0cf22b041008a7d126a309c51f83fb13ee0c8417b88bd1582293c525899517ca121a30ec08513f218744fc820114fa0b646148bad14491876560861d0c3e30a413d82d90a821b6c53e4a2597a6292c4778ad493f324d461383f113f22b041008a7d07f60c8417b88bd17a6121a4fcc0850c3e25f24cac52f1762265233cca4b0cf127de17382d918522eb428a498f931e30a244acbdf112927ce5a389ee8c5b081431649ef974e304a1b8cbb5177630da166c305184e0dc462982cc8eaf2cd43e943b785ce0edc3ab8ab093d727ac190843293d724d461349e999fe2b6a4f1c643078906ae60289788087010c0d548b796ae1ce43148a9f15b1213e45b884e93c303dc37348018ab2280a02ccfd500b220024ecc0f701da2d5c5d246e78aaa07ec31b86e68ceb09ec62e80b28ac317ac33a856083c3223c51781e0930f30a416f8987012e0f4a4e8cc2905ca1bfa4e5c5df03f5263e16c83cc930b0ca464c4575984e2d542ba497d985215041ca83cc880f105c2034603898e180a4bdcc0712ef26ec4a74971975e2e6a4b4c90512d20b024b3c4bf18a10b4e17a82d292bf0c140e5807f80fe0822410c8210fb21c2a4aecb55126a2d624abcbb10a822e724a5c27b0a211ac634386b70d62021421283cc922b2ccc2b1490b84fa150457d49098a822622243cb57090d)) (q (ReplayFast.packedGroup 6 0x2f4c614803f0826246c1068207010a1fbc2af84cf025e2dd41168123008610f41008233004606e44c381e111f1010e6148413180a25a42ba8315130e010c0f086ae8247129c5f54107833e022c60280c708ae19f412e81c10f6a2f4c0988c29007e081c04281f1045e21941d286b30246041c37683fd075e18bc4808abd13e62b6a117c41317a60c846028b7512d210240868a8b0f0907c60458c0517a602c405b80e50fea22dc3ca41c1980a117462c808b033e073c6148321180a104c0e08a8b08120e6444f41c18116073c1908c050382227a0e7cc0513522eb43c54045984e0c1427c804505e5070667c845704ba00fc10680a30cfa07044588641089e1fbc417879b03a611820e0cc290826271412e8457007e081c042820d123611746028233037215ac613806511b906e606380a301120b7c53e81f90402074c3d283ae833f022c60289768043008400e812d039e29ba045c45704ba022c00d8021033e15045e9812d0a22083412688b10c821cf4415419f84ba099402f84570146022c0f880d101a61c040678523018e19f4614819f0372090c128862f045e1c3c53288b111a6210c54481c084a307c4010801b040a15bc09a82510ade1c6c1028bb118ae2ae42e288e104922f12128c20d049a02640fd8bdf13b1090e010801d025a073c51541f189b62cd429841b990ce223c434853109b62d5c592419f8d4622c204cc627033d022e0dc8005003e022c61480c7019e034c0688701014619f45ef81f1013219f406788b10d4502660fd8735013106e60458c29019e03440698701018e028c33e81b903f207c45ef89d9000607ec39a809883e3190445887d117be234c313819f109611ac5458a89108625bc0e082cd120a2d5c56d41c1838211a438781f10575074e0e98a6e845f2b8c572862f0aaa18dc39641b997a6033c33e80d101a61c04101873d013322d45ab86a313e1022e22b825d0a820e54045891b00d629f40448413118d022e06880d30e022f4c4ec8b57011603440698701072a1504291809915ca2b5c39a4099819e034406382650cfa09742aa81b9018e115c02f867d04ba02641288085040e04d401f89e50ba506e616f81b90642008c62f854500d60a2c35841b985be104c2aa81b908260c1416f88dc8373309c640887310be21dc2c686b109b6316a04cc86710d21832045c1f90cfa099405180cf01a2034c380852300062d5c0dc808b019e19f404c862e837321cc43b879716490266572877f19022a2c53f8157184d022e5ab8ad7116a324c3d4855a807f19f422b80c7019e01ac068802314fa022401f80d30e02148c6148bd30116309c2a0830b04ba228c06980d1007e148c62c8c04811730a41218b5512060acc56d818f082632042aa897d10e6217c43b80850b1a136c0a0403f8372033c0358a7d0116022400080d1004630a4069830b0146115c33e825d180a00fc22e82a110ce217c4328795176204b404c858d166615aa04cc12d180a1e545d88135185219f461384f911460264306892d045e0fb416085f50f061a3c0978acb107908be61384f9185210244638305045e17d416342a198520a846028a87025a0bec6028bb1110628ea17dc56b166624843b7874d0b1a2d6c4398883045a27bc1a742a1984e0a8460282fb180a21e43ba877712d10bee04c892d0c150a8620982a1180a2ec44418a3a8543231c426403f980a01ac53e808901a2008c61480d30616033c063867d17a60a8412182b305f6063c640855510e621b442f864b0f2a255c54b86b10826163401f87ac85431fbc0dc867d00be115c067806b1852034c18580d1004629f404483fb07da2f4c602825d12ae231c6138135025a0c1446e8b3305421a52451c413118e21360968cee8ad730a420983d311ba025c61488c703f215ac3b6858c8f5b129c1a44695916a2d5c3518813192607ea1fdcc2715e230a20dcc0cf181219f453f81b9137601ac05183f714fa00040458bd317f221b443c87f50fee0ff456087ad0d2a17d42f68c4507e32d5c58f41b980d630a4051845704ca09742a080d301a20fc41fd83f714fa1c0429180890116231c5e9884d04862d540dc8903056621cc56d818f190121361668c7d166a28ba3cbc4db166a1c22191c37706451df64b786048e4b136c01d83488e2730a40408541131d1a0e62089148c2f2d2c5958c3a89ef24d438944558fea2152051c76d0146034c068845d0e02301458184f705e21fd422a44f7980a2d5c3b6894f17560eba22acaa70f290e363fb886081473014067867d116a1a8c06880d316ae324c3b681310146033c098867d116a1a8c0688b570eda080439c89ab14fa008c27b8ad7184e023c31788130efe102453c81c10995028e05180af0c7a0e3443289690a4611543e88616871b035c057867d0c15028e067813108ae19f445a86a301a2034c5ab8c930eda09741c680a316ae22d4351876d0a462c7c560877d0642324c45a88650a4a2f4c63081fb09961c921c6cbd3071a27642ad81fb0aaa17ac3bf8969075e07dc53c8865173e00044808bb1174e29f456d8ad100d611a43cb86828fa31bcc53c86e48c2f22240e0861688ab23ec0fd855508aa088a341c68304191df65ab8c930b462f4c61489d902ae204c0fd47259026102222bc4570fc9185e4f48b248bb322d4351453d8bd6156a236c7750e29) (ReplayFast.packedGroup 6 0x25fc447859a8e1f29fc3c74707804609ca308c611114117162ac85c48d272a1c507464990921922309ce9d1281115e2d68c2d0c2638fa110c69308ad022e4db808a80930884024464d9f221932335cf910cd517fe7c885fe871f2b4c1c745af95a63dea15fcebf057d02f605e8e94801702f400542d185a216ba2d8c2d10b6116b61688e9285930b242d6430385920c0a2b5c1630ad5048e3ec8122828b282c0a2438581ca0e1233aca59185118a63388674880f039431443819252101a05dc315017505ae0b583808e072d5461d46b196661c920e7cbad039d1abe2188b408d5b26ec59f46a1855628fa2f0c44b11b112f63f88b7882c302c425e412182c204822cfc0b50bc106764db819c82632ffc0984575816215d228cc9a70b3d0d563ee8354833f26f40cf41398a3204e234fc6f514e51a7648f89228d2b301455744578d2e115a23dc28308f5115e22b829c8a1f24e4287422184420c0a2e3cc050b8d143e2f6850e8d1f19045ef8bca8cfb20ec04c46778c861bd43a8465192022bea325cc05113d0b363f587ed0599191e2f28b108c670b1c201459598520e542ca41438ece22d44d5412182860482316c739132d0d961b287390f6e0474467461d88360c74201460d83a22272305c0810a822672302c73b087d0bae17581f6880f0c844908407184d09c659786048127058c2c1802304e101d603a8093072e191a2f7c2e711d615e22f0c0e5075e267a2e9c5eb116a1e0a0e8c1d10cdd0ac6009800d06160ac22e2c5410b7f116c29745a798de32dc36a85ee8177106c05d44b3896630a22cacc29084627422c9c8bb0e6e16d22beca7f045d15be00a801311e906763f9819c84372b7c10d44d9985201ec26c456b855629aa2b2c54d052210542be44b7863a12da1c0c467070105160a281f28a4f0204293454597ae14c61de8b968a2f1bc4449892e8a230c8419486b88a0b23b42f287ba89d310c4067839508150f66444877d07b1135e40984cb0805018601c8060899f3db461385fb0d41068645a8c0117b22d8c2744185830a0682259c4230e2512a60b188c8894f230404143458be60d12252c41b062a312a081c103178112663b8893f0ced11ee0b7826888d722ec3a442f39ca2184c1794457879e0b2a21ec92711bd10d613d896a87f7288c31943ed884a1f12038c12d00e208321eec4a50b610f664448891186d0f563b68b5716510f3619084db0952158a1e1c901189101663168058877f309c4818b650b290e76614839d0e050e96231871e871f1a7434f86d51ef10e166138a8111fe24c4337437396ca2cf21a7c2c90b4d0d1654386ea865722343158bbf0785061e023818685f7302423d42f39cb23332166cc09158211ea161c45b13ad0aee4568434854f020410583c918210a862a785048527301462c428b97a626a45d0426582de033c2e1425d85320a9c61a42518fde09ba126cc29134a1262080c0b51176178453f810084872d7c6744073966601ca117c8bb058506565d68194800f001c16042079cc639943e787d5186d07c65ab8ad8811b31e4520808c83c3266428941d597ea0dca0e7cbb118ee0f320dccb57183106a65d68aba8117164c49540738076136c045407180e201cc0d4405f8a22131c28b8cb303f1008e33e802300be1fbc0dc80d3019e075461480d1168a073c0f088b1185209240f88c2915f22eb20f8c55516822eb447382071852080435181f0840f0cfc1958409084a135a0e7cc27039e2be45d641f18bd60cf45c481f683c322c4614855b15f22eb20eac1b9185226a20e9cbf311220aea0e8c11f0ca106e606781b9039e309c02f8555168207445eb87ef180a209457841d18aaa2c220e7c05f019e0d120e0cc0513cd06e657188fb17ae2d5c39e8adc833f29fc44a412f83f61fe431c88348247199c11686dc820f2a2c53f815680bf017c32088b10e6a0e12045ca050e49017e04581070046099433e80cf150e17cc45a83bf0f0618f402f8321063a251202fc76d024630142df87f500bd048e3b688b501f203cc5af8139098e2342083cc9316aa022a051c54d1539022e61380d30d0e008c11b8a7d0116028c60287b51851028e18589f481173014452839b185226a44f3405f8e2e1cac61740439fa60f747ea4023819e017c0118b570e0d008e01187ee807f309c54388028047115c02180a30042017c01184250116301412e879517622eb4614803f03a6246c0fc81070966129c4c383990abd041e6028795175a30a4602876d0b7a25140918cb3184d010e22b80a30042067c01184250116301433e825d008629a40e98a6f185207440ea81071666017c602887916ae2ca2083c79517622fa448d820d153a02140fc812f05be30143ca8bb118522f4c2678b750c3a0f54613809f07b20c5453a8c3480bf19f422b80a30116073c01f8c290642067c011842501a630144aa810704021fd453e830b0f2a02245d883d50d5a00840e9805e820f073c6148c0517a61fbc4b48b75021a15d45788a8b0f09017e2b288dc8047022c602802317621e543f740238116301401188790eea1ddc4b4402384ba115c0118043040e021459981070116301406382650cfa048c594829317a604c45a389ef0f2a2e7c43287f5075e172c1d2404380be2ccc09a838f007d008e08380d10116301406380a308ae099433e825d0f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d634b80f4868b309c5af8cd3093a22ec2688cae847b1ccc60a41db877a239a0ddcc270c5a2f4c0c781bb0cb6341a07ace51047902de07a8c29184e076c3b68c0503ba12e4595834503b603d405b8c28868b24e449988b50cbe17cc1fe8c050f06213c01189ef0ae61e5205bcc27180a12e4499893907fa0c843b681dd16be33ac2418795154e02dc4b441db81ea19b43f788af02de09ec6138a7b1376008c1b18bd70c6224d43b68b5f108a2dec42b81db03f50bb631b86ed068908f6176823d0b651a5e42885b2878740bc1e1466d81ea30a4011867b01ea30146148023061227144a740f581ea309c1b1893516be300c2e78b1f0ee61cba1dacb5f126a300c59a83b481eb309c07a836282cf104c1588401072610d208dc66d0d2e046c486816681eb03d461446b3966a1d7459240f5819e1acc18d8787086a18041cb80f50b811ace0678413056210041c984348d5331d4613469d8a1a037a0ddcc270be62d7c3168bd312062a1c683864f12ea06ec2aa426b84f609aa34bc4b50cd919ee18e86c089b330a41cb84d88ce330142af43a78e7a2d942f988bb074d19b674e8ea7183a1d3c3964235860608d2333c17511910f361f0858c868f0f341a3463f979e230a028c051018e2522247c9bb1806123a319ca7f16d1182659a8a248bb722fc54187088b4341542d045d7926a28da2d6c197110916ae4dc85d6885322ac2144565915622fc61b450797662df414544e189c21f22275cac10d31075e481878a8093075c02444c5950e220421f449385a20b3a1c2d02d070911b647e889685df0bbc35f43c385de410206fc0df0d7d0e1606f9040869b3f347f1432d9f961aa2005c00b0d2d0cae83f860885a341fc2d542c9878607da129ccd50f5109060068cf4845b287424940c1802603020dac7df036908ae3638c288437035c1c24101815e02c4080418787261c12016c32d0059059e08c82d082cb13142b241618d6e086a08cc2c90b59038e543883280a3059c028866d181222340b2834c80a31bf42838167018e014418a825280a30cac124846d0232309c5aa8903028e127462f81f7045a038c598816104562ffc1208051074a19bc545818682cf059c2758167064204646148395008113ae23686671581059e61486fd02cd01260248ccc870f2d5c3b68b2486ab0b640394253883611b408c88b100a22bec31989010ce1038e6138b5518be2cc433d851917be1f6458f822d06aa18fc43780e304a61e64410869d070d059e0638507023201443ec864111621c2c2ed8395082e0d843c6816709d519ee5958b4718bd176e0988c2716aa2a1c62f8b310b1d059e0b381188b5f11d4353435389aa0d4a283cac70a0d14561c181f68a0f1f643af41658a0e0592275c67b0f0908a6209822886eb0ccc1ba44d78ff2207a265cb570a3d12e63b68b5f163d0ace14189a084373dac6138659095a176c2d741198fca04620eecc050b19067e5a38b2b04350596518816482cf0e5405d412389d6116c08b411f8aa614ba08bc16705e503ee3a487cc8127011c19f40518f56045c159809300a2092407d8cbb184d045e15987ab0eea302408b87e30bc5045e3d587a10db901463ec87ab00462f7c3cc8117072a047c3ec87750dba048c0858050823f1b042e0819f06422a2c61388031206047c0fd81dd03710ace61482b30fc90bae31781b885670acc3d587a10db90ace0cf85f3184d046e25c84b4822f2f7c08b4119980a2a5207dcc2906562efc315831501f623844d387170a2a0cf408d86af0046100a07dcbdf18520cac236888d03ee25fc01180fb074603b408c89ca84a72a14129418f92062d5456d818f0565046618a84d681f70c54315888d18ce008c08c87c50b8216042658a8b0d66273c35e80fb141e23ec48082eb03f5067e18a80230d810146480819e805f014401747c18546008c13947bb8fca301c47947758fc21dd436e47a98eea25a21f7c017002a25441f7466b98de19aa2bcc66d180e15e20f4c90103d22c52382c31b0e0906d65d781b48d6f19643d443e59fa60f947ea45af9ebe16ba30acb550c290e1e2c5880286831d241a04241993e090416d83868c9b30b425c4119823604622d7c5af0c99046608c86b68d3b2a1453b88208af326ec34e4141898e0c742bc8140827722d409d459b816202d42cd47ad9d3a1f7c42d44af872a104c25747a98bf612b225ac4b518390d4e17283528e271f042e646c781021b1a203c5f50e2502de05b84068f4b07dc1168b7884a72d4c5ec82528dff1bfc614479791fe27043c5ca87112907a60f48a128d3b298434e4515884a104c28a4267918222c4133477d81ae0394683442797aa109a3b7ca7f0cf622c45b4470997fa2d4c5a741398be604e409d46d5863a1ba225bc167098e1c22179c4c7096d030606087fe846b0b241798e3e81fb03f4160407f846a01fa326c4ad0c9a1b547ba476782de09ec139474d8cbe2752311c8c1116a099a016c1810059185624e8b58869f301431142c98592333430a8b73069d1a4e32086928557033c15582668e930c5419086b88a632f54298472d8972307415f84b50c251bfe20b86fe8b53373c4a185a88e570ebc2474725864224a4204471f83ae25022c1c1630b05180e301806d13911c665d689a9135d1c5e6148bbf0cad1c4e02787ae8927288424987188b37) (q (ReplayFast.packedGroup 6 0x1e1c10882a3046e0fb41d0839f086908de32d865d16ae30a43158bbf15f215c45858488819304f46268b570192105210ac6cb06ad04f661489a9027a085210fcc27150e087a10acc290cc2198c32d862b08da15fc68389010ae20c5420e8afa83df0d4c3228190827b30a4626844313522ecc5e983e5027a14840f78a8b14f20854292827b046d0856614831505162ecc4d4862b0b82102406880d3084a194c38086ab0a2e2884192821512de29f450583c483df30a462689a917662f4c1f2887111761f7c3208420827b2f4c2908b57184e15d435c8d07120617cc54389330e72193c1fd8a190a0e1694466813d0b1628845f781ef19890a2e5d9844318060a2c3f385e2878b2b7c24b421f984e17cc5ab82110f0e0a8c2bb4215975e30dc4b78899043d084646088b50f0d062607983c480eb0e6c18a85590a8209ec5018ccf08c6282c53e860100ea01ec3c382150422062c096818910e90766435904b03b111d62ac8a030d820ac455041d98d8616840ec43019f562c1a10ec47520960c0410e41d9860211d410e419b8bfe168423a82cf06021434825418d8dca06345c28b95156e066c404418d908206342aa8b8303b1152e18a804d04f6058c1d281f30ade29f4460840b0b861a02210c6a305e90f966148a1f03661a6a17ac7f903f61cc441a407184f601c40b482d285c311d418082ce848b2fbc12241299806198452e81290a9505e651c82f482370c544ea8813023501c626a853f026601c40bc891b05c207e219ccc2901e603dc409828d09110a4607980f71026122408dc41d0811018619c83888087010c1f2805906fa0182046c8b101190306744811a8147108414880a2801b003406045a1a09e1682352d04d0b4117fe817903a890340b436b4301a0aa0c02195d055065511d682a8480865b11d419645f98bf21a922d3c5ff0d4d115e2d38fb48237115c08d466d8d9619b207dc41b01f5195e4b286568e3f28e43d2470b911e1c2a31fc76d170d0f7638f83dc8483003c1204521951218fa1f7c01107dd115e02484568573000415c852114f91c36505870c8e8709ec63e898900f6282a391c7430dc51bf60e5895f025a0832337c9a5188d15c66148bbf18d1122e1de89be8913122c61442f5891207da023c431062a011c17a8c6486eb116c3a342f589f2013c2b882f506e9166e4d48bad180a279a015c02b067e3262179c16f05e514e62cd83108937116c40b42e185c2126a09fcbaf184e2d7c5eb87df1522150c5478539185227144e089c3075e104c5438b5d044a17c4394866f199223dc503813f10590ece5d689a90a1e051c0ed4353908e0f140c8433395661d1a0a2c3150562104c0a2800f02da034c019824108ee0d741a942b181a20ac2003c389120a0ccc00343b187620ecc36d830a896322ec13d831509f21d3c0b1800105ea09bc0fb81c70bd60b1c160409981e603dc258809910e21c8c40886fc830727143cb818308011e5e4e28a530f091e2e3ef89708f0b22ec4e283af081217ac163477f84f60e4c1858a0b04de049c10c47778bea1c8a3a6c74d0eeb17ac117445d862a131c135845d1221195e45e8656879b2cd41e6432785b20c9a172cc29089a0a7c1724611938a26ec18442358f7e1f0c3084049809208d23a7c16304f609bc5a681b718791d1e18b8816805300a453e826a8e6b1cd45ef873795ca2d5446646bf81a609a22d8cbd3175e11b41d78b9a893f18d424f412f917604ba07ac0f51b76373c4a185b089131cdc24443d596660f522c8cbd3175a26a423c432787260c9a280c29f0a01088e11181f68a3f2ccc48a89270d7d04be5e987df0e7a19045e5851f107204ba236c7690b21105639e8bd50a3e10544f84145889a05121a6c4430e8e11b44e083af044a164219dc98306760d323a6cbaf151e270454d44158fbe105224fc6250dda1f5a236c43d044a16440fb41cd8cc615fc3e2846d184d06ce0e681b3093d0f061e088408c8b32c43bf43c581d203dc1e245398c7220ec51445338cc6099a290c1350c89135e0b483e6882b1cf445d84d6850b30d42908415050a14e208fc533023d0486226812114f911ce3bb892d16410d36368847282fb05f41a6474184f61d023a4c27b02c61f02364cb550d911d0601187408e5b212443147178fde1d7a385c7bd0e421d642ea463184f6008c318470991a627c208cce3f02323a2408d470594fe1dfa111c3bd075e088a37ec5f50ab5136638d84d881270e9404942ab873e0e840ba82aa8a9307dc24e85488dcf2a2c218860c8c2b039430a45d18cbe223c2e843cb8616104c2054097812e0f2a26cc76109790b9617281f288db2a1c4e0846c85cb30a417284d88433086457546dd8dde337a363c7970e761312169c0d314fa0cfc169404d82c60c5402680d31151191e39e88bb0c8d032645d86a2808f0c5402380c884630b84118462d8cbe18b43a642538eee094a1dcccb30771002e05e800a8d7f158c496854489b3104c26c4427884e07da35ec15b12991ade067843108ed1a5e31b84468cdb1b3c1af857e8c5b204c14644279202109a2c4c7470b110d9643d8365062217322c9c7f10b2512be06784ae8bc308945d5444b84f6112c2f08237846e0f9a2d4cdbb0b51122e24581fa868b09ec59b4139950e04e205bc0b7033a0d121e2c1fb0dce18dc3318a5b0789) (ReplayFast.packedGroup 6 0x2a2c26c86410a1e10fa01cc1450145001601f827b0d0a198c1ac88c102c6160c320854106c6104c1ca8c270812042c545881300ba1e6c372878f0dea00e40fc800505be07ec1e983c104762e541ab4145807e136459a864117be2d5c359875d0e7a22ec2c38b9317222e042da88350b0608e43db883f17560af442c877b0f8e24ec33681af0445028e0db8043036e028c4308c030fe61fc456a80c88147066c0db802480871904458865f0262192c04d8c050fde1f444e189c11746094c1ec8830805f26a45968822804b00943318166804b00bc5f788bb0e7a0d8c158803f1b9e36ec4a18e3f050e3b2408c827b0c822f7c10a80430726282c106840d1056170c1f98a7d024e2bac230872d004a2762021c8bb0c821f4410a8363184e3efc6dd8303007e3a2405e8dcf128601241e78ec905963db432c85fb0a42028c005829d071e104c5ef840914ea2a2c40982c70eea0c042238b150c5e17d437a83bd0372010c555875f0d1e23ec2fc8fab0b0605142aa81ef0326058472884ed032e091c595819f17722ad44ac828a841b0e4c505827b0d7e1dfa017c02f0cc6059a017c363184e22ec39e82b1007e09ec209864117be08540178bdf1762255c55e87f10f0900be1128a8b15e2100c1cc839301a6147c53e8a0b0efe049c36d8a2b105608341d6802f08c108965ab864117be1dd458a8545077a270c3c28795044a332c55384bc859b1dbc33088b10e0a18bc32087d1161230242ed8bdf0eda0e1c166868f0372185c59884ed08910a4e1ca84130c822f7c26586870aaa1d4420486c11516198c18041b786c6309c0cd821d06c6309c0cd8395007e1504085805d02020d642c184130e9e12443af8593036e0b645c98683109a29ba10ec541043908be5458a4702ad0876602803f0e2e0a4c1c384db045d040632088bb054a198453f89bb09e216ac0808a5718060872152c8bb0e7a0e54209864117be10243608a8b0cc62c5418082a508ea0daa085c395082619045ef8bad1352067409484090d822a2c331835f054a160c1ac88c10d421a0452b8b93021a042c1f842a58d82198c1ca841308122a2c5ef833b0e7a22ec18083bd08ea16d20cdcdbb1c7e0a1c181803f1d1202f46e7894300920f3c0058c291f5217dc0cd834f15d22aac0ce8ec91fd21fc4165829d02320e3c7df8cbb054a0dfc7b685fb02c2207455282ff046e260c7e38b07111616247ab41d981ea091c31381908337066c7df8c291976309c2fd8f6d18062e4c7f4803f0a1a30a42fb8fa91b9e36ec4a18e3f050e166c764811906063a2405e8049079e0b2c0b0881d00160a741c7837f154a0bfc35d89a90c8222ec1fa868f0b0608e47288859205224dc35282e1209621ac4c18fc7160e222c5dc8f57048e2174127419b9852166c4df8bad135206743f8812915f23fa47df8cbb007e143461485f71f5236ec1818e89017a373c4a18049079e3b241658e3f050e04647b68161103a002c14e838f06fe2a9417f86bb04f60df42fd85891eae222c5838fc71306339c0cd81d905f2214c09986cd010a1a2c07a8359036e29ba07ace3f0c82250c6e7803f1d1236ec72880f5048e3a7442e88471032155433443b998522eb44d4836304b22f7c4df87f1033a19045ab873d117608545b789f1037212c4480833b09150df665d8c26854713640ce82a286772d5c2f042a38a1e07dc4b182a286032d5c39e88bb12da1c22046cc0901190b260ce833b0a1e2e4426c819d054607da0bec81d02fa17dc18042a5984e15d40a384c4849f29a447581a9175a1772117c31508260ee210ecbd308262d5c01f80b70a8201d41dc868713b2136c2aa89751995074636682f9043906d607489e0807f00fc0d5403986fa00e4670413f96ae04fa0a1c143049d04fe64989d90ab500fe01f81b4825f309c53d83be81932f7c5668a090ac60b244808a99037100fe097803f0192033c5ef8597054a104c67e80cf095204fa097c03f019e03242098395090612bc2028321184e2a2c5aa890303a212bc6138903019e2f7c3c3873d158618e431781b8807f03241178315025e2a2c23b8663007e0f141e6412f8c822f7c064822f162a00fc22183c50c822d5c39e88bb044a141409743cd96ae22ec351812e878b051448c42fd8dde177c4c5422f845e309c543890316aa15d43ef8bdf0b2e1e2c5fb8bef075e1c5439d8b17119a163c0e88adf15c218bc40f8565144e127a01fc22f08862f7c06484130b2e1e2c1cc89c1007e0c545788a5315161d320e2c2fd078900fe5f78bf7175e110c3ef8c270aea2d54543873503ee1c5438e873b160a2c5c55b803f104e163c56f81c5103e10a424f422f8192104c1ca83cd0f8a198c5788a8b0c822f7c2218b15045e17ac54d43cd86c6309a19dc61507990766814850d03b108761e190290a1a1a74352848104390a2e7df8fe91eae1a2c22b817d1f8e2a9417f833b0516051481c823687db1bb434b43e58886341a1e2c98305150c7e18f8aac86a717dc2d3432596aa0c92145d0290a1a0a2a11bcce70d86143411b414b82962bda192ca8b0dce2f9c24e42a994ba107467e40c99852032454842a3893a19fa145c0df070a08de19586a50925087e5fb8bcd173d08563778cec8193246406442118d9e085209ec53719620aa2064c13d0d0e30a44d480c90cc2198c32d865d043e))) (q (ReplayFast.packedGroup 6 0x26a45d681c1019e046408d8c9907420e7c386411b819e309c05b873512060c9415585c082332aac3f9804508621adc14684a900e9042e6148039000a1adc060cc27016e171c1f782b10ccd01d612c8af916ae1d7439e88a111761eda022cc27016e05c45674039800a001c61480cf0d6e15ac05b400797aa26a45d681c1019e09ec2548c4d04d2059c3c380b70ee6230459c8b570e7a10c42a88407051a09646458b6f042e1cd400381b8800b001403a803910c21fcc0d9403980ea010c002864117be00e45458b1509b215fc06b877503ed00e603a80430c82001426c80c101ea03b40cf8c29007240e40228203008603b427c84770cc604065ef8b570e7a22ec2c386a30c5e06e447d83130bea2c4207aca870a1e10fa076c4d90c822f7c5ab86b30eba1cf429080d717de2eac15d81f7075e24040f48469037103060028075076626a45d680c101da309c01c903909f201d40028bdf16ae1cf445d858701be2a2c0228203162217d42f2831305d5037e45d864117be229c58a85eb03b503060028075175a09140d64075800a1824002844f000a2cd43208bdf007240e4060800509b219045ef8245059226a45d68c2701be0e542098157039a2a2c03a40df800a00e40059038818330a41ca84130d8211d41588409063e198c3808a8b14060a9424a818714fa0a7c1ef81351176063203ac14b17ee0512005c4d9175a06741648c27001626a457c8b3504f60e941ac868507ce0b4c460866305720a6c08d855b03ee177c3ab400b833a2eb44d484d916ae1acc3ae88bb027a2e4c41f8bab067a1d7c0fb847517110016002800b10c2300c3f987f115aa0322005c005001630a4012c0430049002e002804304f600e481c87b5155606743f8807506c6002c4a986630961002e6dd8303007e3a2405e8dcf128601241e7800500863b241658e3f050e04641b18f6d0cb2067455587f100ea17ec5d689a90bee3fa4005829d071e143472880c1004a162433583531f522be4583825b154a0bfc7df8fc713060bbc19582cf05a21a941e182f90d9a07643454075984e15d40a381f6800b048406f8c29000a198401c9039137613c41668413072a0e6c3208bdf020201d42a540df800a2eb409440058242037c614821d000a040206fc5f71f7e04841b18f6d1fd217ec6dd8e3f050e00e481c8303007e3a2405e8dcf128601241e7850d0016166c4d4810b1d9203b47d4827b05960a7408c84cf02c20dfc40e8aa505fe01c41d2858302c60d6434282d314fa0f9c74e84fb1182198c81483dd05aa037c16285b317722c1c7e38983070a1a94170904b09020be4366868b0d46093a038c03f1b9e36ec4a18e3f050e166c764811904f626a47d480ed17be3efc7f485fb0c8239445ab873d117601c45c98bef0d1e20a422580f50cc604cc13488c50ee62a2c41f85ad0f6d03d601f850d0bee36ec1818e89017a373c4a18049079e0b2c7b68161103a2a94005829d099e0dfc17f902901be148445d89a90c821f44351824f1eae222c5838fc713060e1435282e12096120417c86cd0d16091c103884b032101c645d89a901da3efc3208bdf137e01c454588a7162a05da038c5f71fd217ec7d4859b1d9206747b689bf0fe203045838fc71306162413d81930bee36ec181803f1d1202f46e7894300920f3c1658f6d1c7e0a1c08c8161103a002c14e84cf06fe2a9417f8cb9051a03d4038868b03a1064e1dc8663118a04ce26b82688243309c1b140a397aa202c2b389b506760ef201cc0a302661364614864117be06dc0d980390cc619742bf83af06be2a2c23b4039814604cc0db81b31852104c26c819f0f0a028c01c8133032613640cf8121185106ce26c8c030b5613aa090c0430c822f7c5ab86b3117608542c1840d16fe2d5c2c388bb0e7a2cd413d858302c6170c12881c9038e048440983130d7904864f8862f024226cc55b81b30881064e0db80a309b2067c1d3819316ae1d7445d82031026238c5d583050bea0e2421341b7814600e402180d78cb6136405780d70446064c2c18490832719043ae88bb042a18bc0c9419f8c82309c2ba8a87087d04ce01c80a309b22ba40998413036d04ce01c80a30546309c2fd803f15d23fa45d68043135236ec1818e89017a373c4a18049079e3b24165800b053a133c7b68aab033a17dc26c8fa915f23efc1bf8133103a2a9417f823713063f1c58380c104f6067c3318684836f06dc33186510afd06de01f8245175a2ba41518c2713522f7c10f864102962a2c578847701a609ec1d841ad935203b410f8b570eba1cf445d87b7175608d425081da833f1364764819d05463db4060827b02c609bc4608ec9033a030432089431b9e36ec2c482151eae098c046888a8183250c6e7803f1b7639442c485a91eae030444541339b760c0c01f8e89017a373c4a18049079e0b2c2568c430b123d5a046cec9009230742c187ac8073028c01c808d0266008c36041338072028c614803f09fe1d8c59a8249164e1744458888f0cbe2f7c011862d0c5e064c0cf853f04f6058c429813309aa2e2c0d68085060a07e42e48230833f174414d87d30b9a27344e9853883272f7c5268a5f0371052e26c8b35033a0d5c58a89df13ba276c0fb8a3d05fa052c16d84d2828b2f7c3208b15048a0674546848b0d320f8450e8a21021a09c42b288a680bb) (q (ReplayFast.packedGroup 6 0x2d2c26d8b310cae16ec19e89ff0df61b82076c0390836031c24787c481d7031c01c841b091e1f1206fc8b51182031c3c34039807203ac1ca8c2900a2037c61386b9126624e40a140eb984e031c2c286b881bf00e461380c71562251c19f85850d71013e61385f316be24d40278c0e81af031c23880d70ee62d4206bcb5f08e211ec2bd4039975e11b45e980391a0d032613c8260817b26ec05e404397ae1f7c3208042818321141ed404f8be6013c5218148817b271440640a3818e0d843dd409b8eb222d43894099916a04e2049c6f5027501666138b6500b102366138b5f0c461aa203cc81500eb00ec1418423149201e4113867701c101c62118a0b06aa1fea030ca7b055d016661385f314f604bc251821b03ee19cc31e86de809f2a0435a40458afa164c339404381f203cc07588bb05e9001e0038043000e00143468c290b9e013a021c0431231001e02280071231011648c8c29008a013e1b18c270cfa22ec5488005063a1cf45ef8b570a86126c67d89f10afe1a8a024c00502de18c4012404784f605bc38385b68087340c2478005072a2f4c25785c514fe19841f68b57000a06ac64989d903f6010c2db403f93b2142a003c007000a06ac023803f0092198c1354049808e0d34236844303562f4c5ab800508ba16dc64989d911821554351813f03f617ac312872b03ee16c458c859f0ffa0b9c0a0404788da0f92003c005063a0ac433c867b08ea008c06985230376155c003404596da0012021c8c10d4500fe0028317019e10c437b852903020f2a01cc7e913862e6a003c15708560e54002831d098e05bc3bc80068057049c575402584f605bc55f40218e82160a00dc6c505e5002e002831d09761382003c277023e0a12002c007000a0c5418c80b6800f001418a8363184d001600580051806218456a87f30fe20322002c0250036001c00280210d6e0302012c01b000e1adc05b401b80563eac6dd8303007e3a2405e89431b9e01241e7800b00863b241658221000a009401084d90c82067c07a84cf1eda3efc2fd8fe900362d5c06b858718823d5c62184ad065a00e40058043000a009401080d716ae1acc5f7810f0056001c26c819f0c82104c5ea82e5089a14040fe818308ee07dc545835e807340a401c88bb0e7a009400580431286373c003803f000a2b9c6dd808d129616d201cc88b160e05f47e380391fa63f5402c8a33145a191a01cc2e9038900ae0058005004a008412289a9155606745d6800709b2067c5ea80df021e2a2c27c84770cc6011a012c00b0086001c0768024800f002c614834f175a00ac0678aab1352001c3f987f1166a0114218828d095201d2015c00b18520d3c002803913522eb457c8aab040a1554320816304f6170c137866311821b94545800b13522aac002802100562f540e480478132040201ccfa9185200ac2fd800500160d3c04d8f6d007e3a246dd8dcf128601240f38ec91ca216a4085819d01462fbc5fb80391c7e091c5dc8b07060602f41e782cb02c208842678fe90a1a2aac2fb87f10b5e162412d868b154a1b4417f898305de0cac16782d10d4a0f0c17c8fbf0d9900e645d873d16ae30a40ce8bad17aa161c26c875d161e04340fb896309ca06bc0d8869b03722b8c11a402b800a309c05b82a30041002e015800b000a081401c80470042013c2578cf117be2cd46138b550e0629ec48187650ec226f4306404f804225742578c26808f00e401584af016d00e6002800b007218240104039807e002c330802b0a82001405b8b570c1222ec3a1839b09c500ae015800b18522d5c5ea8c0313622eb44778ad50c7e2c7a015c0051176002c6148661040a2f7c4d28a7f0c660e42005c00b072a104c01c800509d20ac418f802b05260e6c38081f302ea0492015c00b0072104c27482a4801700e4614800b086200ac027807100c2011c59a838717fe046a023c00b0072011c015406180560084002402b985201c45ab876d115e20dc4028bdf049200ac27f8587021a05e418881b1012500ae0058119007200ac03041198016046401c40718072002c64c83a1073e1c32005cc2900ba30a4002807100420674122810f18520014038800b0041043e26c8bdf16ae1cf42c3842703e21484086810f15f901c66148cbb007203b403890390335026e5aa83a706e61cf445d85f30ee61ec413d81de80bb301438c4039800a00e42098395081202dc010805d184d00e66138cbb185100160028319007204a46048a2f05f62b3449e809b016e001425781208137026c1c58aa705e104a601c8145000a04a461384af024105164308c030fe61fc456a80c8825300e40028c030bae1dcc397410b8c9a042a090c005063200e40908c091852297451782fb0eda22bc566893d107e09244d28ac10e3e0e0c5538c8a824300e4002872f0ee62d5c140800500720c64397877311762d5c6268aa915a9046e1248b3503a613fc447876317be1cf467d836912fe05e416d879e81271f6c175404781260e94023402b96ae033c015863f1176004c00b870d068a21fc554411996ae1cf45ef88cd15c61cd42188c29019e0aa408c40618e7a2d5c2188bdf019e09ec01584030c7e22ec009801702d2049c58f8b25080e1c341a284db1552068c03086d88233311c31f88bb107e1222085c4b50c260afa01cc10b0072136459a8bd5000a) (ReplayFast.packedGroup 6 0x3e407987cb034e05b4281806909ee0d02052c9250c362e4a051c8c110ee0d9a04dcc270b0a1dac61c406180e2033c3b580330176309c2c2806118ce170418d809b12a230e450581270565026e0678033083609f403b806f01ce00ec5394061806602ec6138bdf00c102460ad866f0c72054a03cc53b083e0a22038c03304fa033c20d80bb063a1b54613807100661b5405d83b5184d01c60b786550076131c0d28603020602442bc404d8ee61d64579403380660e841cf8a0a80672bcc1ca8c290b35002e1908005000e01c4614800b07460e8403c804d016e00cc19f852316ae026c051827b0ad2011c0b582f3163a230439f84ef014a1edc56b87af05ce2b8c2fa811d03f60cf434d8bb104222f4c46a8813138d028e5ab80791925026e03c82b680670014589832100e2028c005804d00660014069862307462f4c6108759027a02dc614865f0ba20ce404d4033800a034c311800f016e0e841d1839f18520334263827b048200cc21a8b571226236c2fa855d0cbe027409a823d06721e0c2ad85cd0c5e04dc37886f315f223a45ec837103d62ad2026c00b014600140548a63009902a60388c29015210cc00240a9984e32ea03ec26900fa070a026c0d3063209ec026824116d6309c2fa8aec80f301e405180050dc602da03cc1230009008e45d873d0a0a2ef2005c005001601e4011845b09ce0bca011c00b00f2001458e8b1301d6002c03c80ad015602a4125810900460d62084c00b00f202a405580ad0496028c4fc40eb816e10bc2778aef190e17d4189400b81d6028c0388c29000a002c00284bb01d6028c19084df0ef2047c22d8465162629f413d826916d6197c271829708f9002e61380b712062a1c5aa800b08b611942338575028e29f45ef826708fa196c6524079814600141908079021a02dc0848125025209d413f8af5077504a6139829915ea0eec09441258212028c3af85c28213043405b807901460014190802301a603442918487024a09bc0978419081e0974084412f81460014011832100f2043405b80d301a2148c243812504de03ac331807118521024545842b02520a643af8c710eea06c41de4129986a130c5ed412584ea09fc57a85b8821b028c0388c29024a09ec0864125800a01c46148bd30866309c481869280f3028c0388c29000a01e413d810d197610cc613407980f209ec084410d800a11942338a7d00ba09a2084c0eb117602dc5ef80a300e230a4002832113521c5c13480d30cc60344351852316ae121c148812e80f314d407580a300e230a400283210aa62eb429785bf13521144232846714fa160412c810904f601e413441098e9211fa075c31901d601c407140eb800a033c0518b1d13f22ce2071c005016e2614071862f06ea2f7c39e81f081c703a407540a382de0012038c00502de0014038846508ce29f433d80a3126a309a051c00500e211942338a7d0cf6292c5238a5108b62f4c25783ed0c461a8c0f1868703f501c6038822f000a01c4257839508262f4c19080a3000a01c42578a51090e04a4619870512da04c2051c67b081210cc5458663004602dc1f68b57025e1a8c460810880e3001405b8c27150e2f4c0998071000a0492038c13f184e2d5409c82b50efa01c40028a030c6e0e542098a87120615045e9820102be04a407180a280e315fc038810d098904fe31785e7027e27ac002413f8cf6008c33186a10211028e508831f014504e60028123016d04c65e9862f02662f4c0984133984e2d5446685750d8d04c65ab812f800a04bc3718c92825f18bc0fd88fb037104a65e98a4f14a2121c2d18c2907da188c3af86a316ae20046498618824b09940928a4f0b4630a42578935184d04961328321090630a458c85a282432f5c44340bd82fe2bcc09080c717a6144405e861f08f104860bf8af30b2230a208fc17f001e004c3d9406d80da31ca01ec11f180600e413e808112122f5c4c48bb112ae16643f987f115aa02d424c84eb0ac600f426d812d0bf9047e25288bb062a031c320803904fa0204484820517ae264423b8a8b112e06f450a811f03f605642f5812112020ef2090cb9b1762262208fc5e5114d046e0118308823300e4040827d076e03de26d8b33166a00ec07b40b98172040a087cc2905ba1bfa085cc050df10406260871081ef0d2c182812d131a061410740f59852105c11540ed81020a542a6820a81d730a44d28a5d01e603dc2444079985204c4343876d16ae197c04e862f03f6186456b8bc90e722eb462b8af9166201e418840cd800a309406640df97be2d5c580813f0eee11f2065c09d0c31028e519899280e32a1c038409d8cbe176203cc8b50ba617ac47281ed066d01c607981b480a32f842ac818e80870c54201835d06b605cc291874a807300e46148051013900e602880390086028a028c0790072010c02880c7050611ec099831500e2319a03cc7df0ebd01c66018c291a022b342834051818e0d84141826900f200540384043808600e406386ad00a21f9433840518072014406580c715622d440b4837918522a42065c93f180624f45be8a9480a3014407689c50d2901465a88169156203ac1858c2900a200e424784a508360c540638403151600ec3158bb3138a1dcc23d80df01ea2fbc5ab852118522c8c26d8b2b0cae032c19e40f58a4230a458f8a931642)))) (q (q (ReplayFast.packedGroup 6 0x106c13e8a7308b2021c46b40138016031c009876b00ce00cc00580c7122e0d9c460827d128e0f9c010841b0f8900866138a87004100de20e8a5d0a5a1f14010c76b184e2d7c2f9858503121ca200dca8719ba2c3200ac00b018e000c019801500360c34613839b00e9006e01980150cc2002c1ca80c7122e1dac1b388c100062d5c00d83210ae6291c49f88f1184e25b44098bd306c9006e009800b16ae0054063876b050100560058417072a031c48b876b06ce23040198b7106c210141908c27151611145af85f30c6e1ca2001c00b007209f461483950a82105c0408a9f01ea0f44031809503f2000c01b8a728007002c01c827d18522a7c2a08395082e02041e8806301ea02540fc8003002a00cc37a80891216198400d806b004e03643a883150c86180450589ec8037002c0638033184e006c25383668037004c27b4015801600e4614839501ea242c044806b01f5000e005803904fa30a454f8541072a105c04083d100c603d404a81f90226045400183c9013e031c0198a03002a30a40058039072a00cc06384170f1a09f454f854101020f44025806301ea036437a890b026a004c33084f11806165400d876b010616f461381e50232136c5c2801b0ed625d42b18783164a2b043d38606802b0d842028c27014210dc21c825707d60fa426e884900a20952009c0130016031c019801b0d46197c32a4013801600e413e80c7006619540098395082e0204305804311e2005400580c7072a00cc01c860b008623c45458081082e195432f827d012600ec5394015984e1abc37a803b14e5004e18e8013002a00fc019800b018e195432f8c290bde2eb42c0804d004207ea021c39500360ca41988c2700de17cc54389e2804330a40058039175a09f40b78021008501366148627009a053c2b640438076010a026c6ed02aa111c5458a45188d010e62b83350992097a01fc015007e30a4005845b175a00cc32a865f02de031c00d876b083629b448781230f1a0234525804e807f2d5c6494015801600cc32a80c7073e0e8400a803f01f2197c3b587230246309c5ab8098807f2d5c64940158746002c61486550cbe031c00d8511002a17345e940218202036c42940138016031c009801b918222d41b34013804200cc00586550cbe031c0b783a9002630a4026827d00fa1c140d08059003600fc38587530baa07540fd8137133610b201fc511083600ec2638b57069604f43d14021807e002c0638013185205bc13e807d009a2a1c2f98337004229b201fcc270026002c32a865f018e144400a801b02de0ea4026841b14da187401d84c7073e0e845458043004217541a54021874630a43de888517a5006e0098c29001600e413e81350e421c6c0fd833d11d2006c52e89a50426093200dcc29067a00cc288800b0072031c00d85cd17a5006e61483a30622160420085eb01ba1e0c5d886910ad9005661482ed002a309a009c00b0072242c09a839504fa0f2420b80c7006614445e9878d00821984382862f002603e447d82c3140626ec4044013914207ec3998648801700cc0028013001630a405b810700362f4c023837516ae23046498619013a1a8c3318c2080371bb431b83ed0ea2198c33d400b802602dc002803317a60174331800b008e0dd44608021007d002e0198013016e0174069800501a2148c33189a9175a002c28c831d01d21bb431b862714460fb43a88a8b020e226c32982e708120e7c19f8973040212fc00d875b166a07dc0458b931589006e02e80d3000a034429189a9003501764d48bad17a6001418e803300ba03cc07486ed0c6e189c51187510f021e4a02ecbd3002602dc002803306ea2d5c6108c93019500861ba8686802b0ce4409866e8027002c0108013138214644cf8c2905ce104c1ce4013804203440ff801500262f4c002817b0c82099c048802101a200cc002817b04ce00540098071184e13f4019865d00420344002817b04ce19041d08bd3000e13cc03085df00d212dc08b8c210b8628a4230851b00ba082403d8c2881230ef40fb873b09fa20a2038c5ed15d901a601080d1000a05ec0ff83a910623082030c8a7058e29fc2e04021800a01a4613802103fa148c219402180c230a40ce800b0a3200843208bd3000a0ef40fb873b10522304023406980c230a44d480330c822f4c002817b12062a1c50d8735067a22cc29986dc80c301a4038810700c22404002802102f610cc0198641000a1194233852314fa07f4308826714ad018603089bb112901c66138a87120619040058b5502720b5c650860480d3001433186610cf501860028413072a0c7c291843280430084002403380d20e54019800b00c21464002831d019e0c645b68767184202dc24688c116ae10c4154837517be1cf43a28091042d01a601980050b9e0c6403480330016018428c8005019e2db43b380e316ae123446086d280d312bc18c80b680c330a42578319016d00ce067803904fa00cc04d8061063201a2030c03300c20c843744061819e00cc03880610176309c18c876b0f722d7c40d80a3163d026e61480f50a82105c0408a9f07a2018c04a852a80d301c401980cf00c202ec61385850ed6090c5af85e901460c3a030c0610e66033c038876b006602ec613858516be2c7c051831904fa1edc0cb80a500e2033c01980bb184e026c59a84db0076) (q (ReplayFast.packedGroup 6 0x309a007c9bb03ae003c13d8032801f2f4c002873d184e00ac27a8a7f0cc200d4482802f001e1dd201aca7f1376225a019c00312f629fc4dd826d112e2f4c002873d184e00ac27a8a7f0cc22414017877501de03c4160402f800624044dd8c030a6100ae330802b0e7a22ec53f89bb0c822f4c317846b0bd600bc3308ae314fe22ec5728049006500be1f1815b08de0ef2015c6ef007d003e07f80fc801300040028003005e00243b9877100c22eb44b187268013000c00080090056202a004c003006a1fcc0178005083600041a780c7001209f45eb873d16ae300c0078b8f04da100c46083150f6e20fc4028c270be215241de88ff15ba066426881fa806b001420d800100060d3c063800904fa2f5c39e8b570ace300c007876b04da100c46083151546309a017c0050836000400180c7001200e413e8bd70162039410087f10ed21a246368135180626a42018b9b12a22ec421d402b93520002004c00100060d3c00289fd151600140008003069e09f45eb873d16ae031c3b5826d11821edc004883f13522ef45d48be3045a1904546402784fa00aa011cc290726043a007c9fd000900060018023001e00146148c03008200043c48c95184e001406b4023801e009c0028c290102105c22f8bb1051e00e40118035009e00da013c001000a031c013879500260dba013c0010ee6183a011c00116660014614800f122a0e0420b8725151602040058a17122a249c57f868280272ccc23988790a120ff2007c0011852003c00980230fe61fc43414023800a3014030894702da0c2a009cc2907260e5c4e28005141601842af400f818e0012000cc290002008c613803b001e017c61480010046309c01d8005002600f40fa8127051e02042118397072625441858755005e18ec02d802703f20b7c04b8228801f001402f80810846010c60284b9001e0c8435883ab0411010e66d8004807b001414789a1001e2d4201dc0050002336c0008023184e001406380610b0a12e2017c005051e00ec06280e0804730a40018023005d0056211803b0646017c1478527002a31740f2851301da0dea017c005018e001400e8991008d008e002800119b500562668a66802730a401e805f025a0004002828f185202040098005051e309c096800113421d74030858c802701b4515400f8eda0772000cc2900020054017800f064212e418a8c26801f001402f8c290002182c02e8541051e0204211803b072a1d541e880e11312241c025818b03c9000602180051852108c01d802f009a019c00980510ee6000416c83490d62062c4c0800f0045010e50580051852108c01d802f009a019c009828f010202fc07080570b39004e0028013184e00f401d8423008605a4147808103f2256c16c80c300c60382033c02f0ee60c841a8406380be00140a8803b0846309c0218773051e020407b81f913022c8462e895b00c624f40c582e70c7a07dc63d815d0f29018e08881050ea101360b4816d005e1dcc0028c29061616f4633402f800a30a404084230076301460180c7009a05b40b487ff06f20c2c4a88c270f1201bc564864301ce2304222401d871a1154560801d05f500965e980250e661cda012c003000a1644012826b0cc600ba02ec011002e0172029c0b5015e0cea01fc8bb007d004e0b7801280a309f405c404f98ee013a026c27d14e5011e6028120807b001401e402b807204aa007c0391239001e00383931852023c4e280c7000a075c0338c26800f0354029805117ae031c002800700c602dc45d873d14fa003c06786a3066609ec0238b57024e00ac53889f104321cb4026402b84f600aa031ca7d018e014c1fc800f01aa033c3c88c27000a13cc199806280a3000c1fc8053138a0144038402f8c822f5c4818a870dba00ba038c0c7000901466148bd701aa01c42a38961019e01d461481d7184e13cc5eb854700a2018a03acb5716362c645d58519077901c6325806880d72f7c1af406992e62bca033c9ad086600041cf8bad03b602bc19d40398072001a02fc039000d01160018590806f26240a6401f88460a3c00f402394fe01145eb83bd11761794011401d803a199401b40558b9618a200fc07f00bd0076001897a8033006400e801f00a900de001897b1376019c003803711961984320827b000626ec5e9831d09e6300c5748b9f185209ac22e85b7176205941fb88c1055a1c3c36486fd06d9019e0eb8c26806f000c05b806716ae2184132845d192600da033c00310aa099405b8a7f0cc2019c001897a80cf2d5c5e9845d0b6e324c4ec88c10065018e45d80de80c33014579405d98520c1c259405998522eb457c4051800a301422e404f88be02540e7404d8e7a22ec31a882a80870c8c16f8377068d00fe53f85e50c821baa01bcbd30cc229fc1f686190d46230402340338e0a08fa011c9bb0c820302009c7730485002e13e869e800700cc00580c70036004c320803f0066002c06380030ed6004c00d86410ac200dc1248022807f01dc20d827d007629cc37a8b3a806f000c00583a3134a0c44633820112a1008e320856116ae2f7c011835f0a2900863cd81bf090a07ea00dc41b0035004e00980330016031c48b8367118209f44a383e70042000c01b8af309b62ccc01d807908360c543e2807308160d2c4d280a7007e021403b89f7141500fe00580390396) (ReplayFast.packedGroup 4 0xc5c00f4019805e158c00c831501ed007e00d8005007200ac5d8801e805f00140008563078e01ca012c9bb126a006c0028c27064200e413e892917a600f40078025176230a4000823300ca00bc00d8005084632cc0f0402f800a000c2558af2804b001413e8039054e0094614401b800a1904063803f0036001401f802f018e252200dc0530ebe0ef400d806a807f00fc4d48c28807f00fc4d48000807f001406389c513760c2200bc9bb000a031c4c84011800a004400b832f0ffd007631080048007000c00e403d80062af201dc003017900de001810a806b000c338403380061642017c0030c9500ae0018abc8053000c23c402580062a4a007c0030f69001e00186f8800b003c01780d50c8222ec0028025184e001c4c282150e7a2f4c0198af1102618bc0f8864117a6003c0158025184e001c0028af115162c544c2802f01aa1dd41de875f064e00a2019c00318522aac3f889a900b2067445d800f005e034c06880d5000a00946138007130a0ccc5ab8c930a7a109a017c003001e00140128c27000e261418e864117a60ffc18488bb151630a458a88a7155617ac1de4007800a00ac003826a8057000c01589c5008d00ae001800f0b2230a408d8004804b1904543800f004a30a44818343000a1e44184400f800a26ec007831703ae))) (q (q (ReplayFast.packedGroup 3 0x9600280c704d60022011c0050012199401180451851008e00280090652105c012845307260b7417b8bd30102153c01183d71352201a012c0450049009e001800500820e5c4b94025800a000c00d8009004e1d540128329007209f40028c290a9e0a840408001025602cc016830b0081009e0028081004d009601280050102009a012c00505c6105c040854f0dfe19d44e2830b094207f41fe80348047008c0024007980a001c3fb87f51882147402a880e803f106c002401980d20012001cc030006003c61440038006009435c4003800a006400180c7004a09ac48a40198036001421180390102009413e80191376) (ReplayFast.packedGroup 2 0x10f401a892d07f9001e003816f0011001e00d8005001e008c5d689a9035206540638af30c62018445a803700520c5443e801313f6005400f8965161a001c5068020802b000c0028329018e004400680330031003e001800500360024063841b0f3a0c542088015004a301400740159852004401380c90029)) (q (ReplayFast.packedGroup 1 0x31c18e841b01020ac4008830b003a00c4005813a801300143328008800f309c0018005018e001c000832918520044013800d0032005c007806107aa) (ReplayFast.packedGroup 0 0x2401980011852001401d800700122a1c32f80030036001c004800514da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40080000000808000a000000004000000084020000824200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40080000000808000a000000004000000084020000824200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40080000000808000a000000004000000084020000824200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 59, 77, 86, 91, 122, 157, 159, 175, 183, 215, 226, 229, 231, 235, 243] 0x808a40080000000808000a000000004000000084020000824200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
