import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x173ee02a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d439835) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e636c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea15429845) (leaf 0x10f1fb)) (.fork (leaf 0x1622b448831) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18ff1862e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c629451883) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1548f8)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842c851) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ee1dc39857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568ab) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15e2444788b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc59893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x202304588a1)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239452865)) (.fork (leaf 0x17a2744a81d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233448851)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61cc31853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x114a27)) (.fork (leaf 0x1ca2b452825) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f636c698cb)) (.fork (leaf 0x1aa2644a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1541a815)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1528f4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3746689d)) (.fork (leaf 0x1722644b889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xf21dc39837) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca35462845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235462855)) (.fork (leaf 0x19a2b44688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x63e)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca19431825) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744d81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234467891)) (.fork (leaf 0x1021fc3783f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436851) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be3746d8cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xba1340e80d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(finish h)⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15687c)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a839) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1822844e899) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x7506a)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce19c23827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e6354698c3)) (.fork (leaf 0x19224444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3746684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc54839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10915d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d42a835) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1d22c454889) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1aa34c62895)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2d459893) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b9)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10a163) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a233c66851)) (.fork (leaf 0x1021f43685d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2c45782f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235464859)) (.fork (leaf 0x1a224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12222408809)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1558fa)) (leaf 0x1822f45689d)) (.fork (leaf 0xce19431843) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11b806))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4c821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c63897)) (.fork (leaf 0x15e27c4788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x87)) (.fork (leaf 0x16a2cc52895) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea39452865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x18624c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa25449815) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee15c1b817)) (.fork (leaf 0x1822e45b8a9) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1538f6)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2781f) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22644a889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1dc39837) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3746a855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc70881)) (.fork (leaf 0x1762dc59893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca1b432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1422744681d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0x2022043f861) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x109147) (leaf 0x1de39c5786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1a625c49883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15787e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846e8a1)) (.fork (leaf 0x17627c4d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844e891) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x10d18f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc59837) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a324628c3)) (.fork (leaf 0xde1b435863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be2844f897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b635c69893)) (.fork (leaf 0x11e23445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622b454831) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d439835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63d479873)) (.fork (leaf 0x15229c52889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45a899) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1518f2)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1742681d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xce595242))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca31461845)) (.fork (leaf 0xde1ac3184b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e636c69853)) (.fork (leaf 0x1962ac45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1141fb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b5)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61cc35863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2c45788f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3582f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x16629c51883) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14620c11803)) (.fork (leaf 0x16e2cc53897) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x181efc2a8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619c32863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f899) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4888f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x85)) (.fork (leaf 0x1e62ec59893) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1a433863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ba2744681d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa2744a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbe15c0f817)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17aeee2a4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2b84f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644a889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3446784f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45582b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10e1c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba35462855)) (.fork (leaf 0x19a2744888d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62d459893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043f87d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c428831) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba36c698cb)) (.fork (leaf 0x16625449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1887092ac)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239464869)) (.fork (leaf 0x1422744c821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4780f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc598a7) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32849) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b635c698c3)) (.fork (leaf 0x19226444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21d439855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10e195) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc4c839) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e75cc)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3546689d)) (.fork (leaf 0x13225c4a889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d42a835) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63cc69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea35469895)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e639c718c3)) (.fork (leaf 0x17a2744d895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b6334658c3)) (.fork (leaf 0x108a0f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a228448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15222414809)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b839) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x10a16d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844f891) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x13e23c4580f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x6604c)) (.fork (leaf 0x1ea2e45a835) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822e45b839) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e859) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6588f)) (.fork (leaf 0xee1cc33837) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc5588b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e891) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2b44680d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f470881)) (.fork (leaf 0x1762dc59833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d432845) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e81d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e234466891)) (.fork (leaf 0x2022043c841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da334658c5)) (.fork (leaf 0x1e61dc39863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1101ef)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x18bf102ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d88b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15629451883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x12223c46889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61b435863) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17e2844f88f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1822c456831) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x121812))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1722a453889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de344678cb)) (.fork (leaf 0xf21d432835) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xf61bc35863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1be2844f81f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e636c69893)) (.fork (leaf 0x19623c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x110a1f)) (.fork (leaf 0x1e22c456831) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2b3)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc588af) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x15629c51883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12620c09803)) (.fork (leaf 0x17e2dc59837) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1dc33857) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45588d) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4e821) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x15e27c4888f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1161ef)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b634c6589b)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a6ed2a4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe15c2781f) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc33857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45588b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3646a895)) (.fork (leaf 0x15a2744888d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17a2844e895) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021c436831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f637c6e8db)) (.fork (leaf 0x12e25449883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1568fc)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x116a2b)) (.fork (leaf 0x1b62744d88b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1c22844e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4780f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x79072)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e635469893)) (.fork (leaf 0x15226444809) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21d439865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45b899) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1776e72a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1942a835) (leaf 0x122814))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22e454889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1be27c4781f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2444688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bb)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca1a432863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e639471863)) (.fork (leaf 0x1422744d895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c2344678c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3345686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23646a899)) (.fork (leaf 0x16228448889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1322240c809)) (.fork (leaf 0x17e2dc53837) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x184f022aa)) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13e2744d81b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce33c63847)) (.fork (leaf 0x10616d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c63857)) (.fork (leaf 0x19e27c4788b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x5702e)) (.fork (leaf 0x1ea2d459835) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ca31452865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622bc568a9) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822e45b899) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x17def42a6)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10aa13) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1cc33857) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35462895)) (.fork (leaf 0x15a2744680d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234466851)) (.fork (leaf 0x2022043f841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61d439863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c698cb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b627c4d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227448821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23646b899)) (.fork (leaf 0x11518f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14227c4b81f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b635c69853)) (.fork (leaf 0x13623445883) (leaf 0x128820))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c456891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1622a453889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xde19c17827)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x176ee62a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d432855) (leaf 0xced96242))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c63867)) (.fork (leaf 0x13e25c4781f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b7)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66891)) (.fork (leaf 0x104a07) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1662ac51883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23646a899)) (.fork (leaf 0x16224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x18620c21803)) (.fork (leaf 0x16e2cc53837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15587a)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619c32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x104139) (leaf 0x1be36c6789f)) (.fork (leaf 0x17627c4e89b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c6388f)) (.fork (leaf 0xee19c2b837) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f899) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19e2bc4888f) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7)) (.fork (leaf 0x1722d459835) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae35469893)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x153876)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3746a895)) (.fork (leaf 0x19a2b44888d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda19422825) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233464851)) (.fork (leaf 0x2022043f879) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1da344668cb)) (.fork (leaf 0xee1d439863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a625449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239454869)) (.fork (leaf 0x1822844e891) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc59897) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xea1941a825)) (.fork (leaf 0x1f22e45b839) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x152874)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xc217c2781f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422644b889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2744688b) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xca18c22825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ba2744d895) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233c64851)) (.fork (leaf 0x1021fc3b83f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x19222424809)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x185703604)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b62744d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0x124818))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10d1c7)) (.fork (leaf 0xe21bc35867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c48821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x6704e)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0x15224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc56891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x154878)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842e851) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc2b837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc5582b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f89d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3544a855)) (.fork (leaf 0x13e2444788b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023f460881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca1d432825) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234466851)) (.fork (leaf 0x20220438861) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61ec39833) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1131ef)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a2540e815)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12589a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16629451883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3a473867)) (.fork (leaf 0x1be2844f88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e635c69893)) (.fork (leaf 0x19623445883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c456891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc2a835) (leaf 0x121892))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a453889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c14cc6f50fa10a464bf8290852f2eb44a28abd11f10a563468c510d1d0a4e3d0879f02550a464be812a831f063c5d5428f8fb631bc3e9428d8c52289c4f5428b8192036c09942898eba318c3af4287928625145df424990660922142c73318c61cc2140c10d026509f65d6873111f203841184277911a2cbc537427598b22eb436a812b118e220447b426f93061e8431785da84d726040954269975e099c60b833a84cf0cfc5d74265829e14d2131c27904ad097e212849284bb0bc4176812884b32eac0a384bb02e9089e17a822684972d543e842498346095a121c3e107ba04c2112c70f044908fe56a8ad7047b06245d5423b80122dc45688b4d172d08de49b8c77127508d65d98b1f190e2c6a119ca4d149e04aa118c947128204ca115cb511765089e1798128844b1bc452786cc84472eac3b38c5f0ec1086649c8bae84070d141a581308403410482841a983523aba0ffc1a91d5907f60d48eaa83f706a475441f983523a9a06fc0df1b8d07de06f8dc483eb037c6e141f381be37020f8c0df1b7d05660ac8db883df05646db41ed82b236d20f5c1591b6507a60ac8db082bb05746cd41e782ba36620f2c15d1b2d078e0ae8d9483af05746c941d3830234e20e8c1811a6d073e0c08d348397060469941c982be344a0bbc1771a05071e0bb8d0082f705ec67a418382f633ca0adcce50306056c66b41c58306334a0e1c9e918fe27b20e0cb5111522a4a0dfc977143e279a0decbab0ece31143b241bb975e12e4169833683731aac3568bbe836f222455288c4807f00fc09441b59d8e3b240d8c8ab05aa2eba0d4cea300023a920bec95912ba2efa0bac185175505265d386f7029105ce39c8c3b0e6d05a6685808b1a1905766c781391b2105666d686f71b5d055e6e48dcb02ab05a438a8baa81bf36ec09e8dbc8143037c6b3400b801635dc6b38153001605fc0c08d77014234a469c8d4b001635e46af8d5282a734f45f88d3e8143359c68d8be71a39002e0d480a1030234ec0bf8d2d02fa34640bb8d0902ae05540ac815d02e6054c005904f209a3262005c00b194d054e0a98cb482e705cc65f415d82ba33320acc15919b905560aa8cec82af05d467d40a1830205fc0af817702f6353c6a88d3f1a7234a46958d1d1a2a340c67a81b102b6055c66a8cd719a233140508cc2836333943428ce08353358c6a941838306330409a8cc28307055c66241819a5e04ec698417f82be05f468b415f82fe06040af815b02ae339c6748ce119aa335c6688cc5013e330a0c0c17b19ed05fe0bb8d0482fb05f40bd817519f105f60bb8d0682f733bc0018cf082ef33f409b8cfe82eb05540af8cea82ab05640aa8cda82b305740ac8cca82bb05cc0ae8cbc82e705cc0ba904d2096325a0bac00b194905ce0a98cb282bf05540ad8cd882ab05640aa8cc882b305740ac8cba82bb05740af904b209232520afc00b194505760a98cb082b705540ab8cc682ab05640aa8cb882b305640ad9049208e324a0adc00b194105660a98cae82af055465b815702b241148218c8e82b3002c64e415782a632aa0aac15502ae411c8228c9082af002c64f4155995a054e5d38ca880172e8c64d4009801230e40054151801230dc005414f801230d4005414b801230cc0054141801230a400540078012303c0054005800a2f3c003413d800a2f34003413b800a2f2c0034003800a2f24003400180022f1c001413980022f14001413780022f0c001413580022f04001413397522e945dd4131974e2e8c5dc412b974a2ea45db412997462e9c5da4125972a002a091cb67001504865b1800a823f2bb4005411d95d6002a08dcae70015046651c800a822f28dc00541159186001a089c8c1000d044645f8006821f22f4003410d9176001a085c8b9000d041e45b8006820b22d400341039166001a080c8b1000d03de438800281e721a400140e790ca000a072c85b0015038e384800681c31c1c00340dd8e0a001a06dc703000d0366380800681af1bf400340d58df6001a069c6f9000d03463628002819f1afc00140cd8c3e001a065c61d000d032630d8006818f186400340c18c2a001a05fc613000d02f630880068177183c00340b98c1a001a05bc5d5000502d62e980028163173c00340af8b9a001a056c5c9000d02ae2e18006815316fc00340a78b7a001a052c5810005028e2be8002814315ec001409f8af2000a04bc0070aee0012046c0070aea0012044c0070ae20012042c0070ade0012041c0070ada001203fc0030ad6000203ec0030ad2000203dc0030ace000203cc0030aca000203ac0030ac60002039c0030ac20002038c549001101be297800880db134c004406b883e0022034c2e90009019e170800480cb0b740024063854e0002030c2a50001017e150800080bb0a7c000405b82b60012025c1570009011e0aa8004808b054c002404382a20012020c14f000900fe0918000807b0484000403b8162001201cc0af000900de0568004806702a40024031814e0012017c0a5000900b603a8000805701cc000402980da0012013c0610009009602f80048047016c00240218066000200fc031000100760028027000d006e0028025000d00660028023000d005e0028021000d0056002801f000d004e002801d000d004600080170005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3fc20a1c0c904f900fe5d88b790922125c0b7803e824f04e40b18143024d0e3600088d1114a21da1bcc00107210d7e3b7838c862704e41894077826e026c03b435986f22eca17bcaa115460d7c1ac42dd827205840a281268013002416e42b1826e0ac2137c13704dd0b5e17782f7037e2eba0dbc005036d089609c8224839f043c5d68113039e0b5a0e8c1d117610266061813701320dc40d783a888fb19b46248672816704ec059447b8ece2eaa23cc00710c511de3b28baa88df000443b414b82962bba0a7c14f16d111ae00288c488c324cc5d7415182a2152a11dca2504750aa600082a888bf000c2e8445d91fe2eb222dc8fd175908de11b8bae88b324ec5d74457926a2eba22ac139024d108e0a0842288a704f4386444f826e01da190c3211759113609a80348317062c5d542eb800a0baa0c3c1871755112624a8bb0888f123c5d8444589262ec2221c4911761110609c86cc86730ce45d7432986522eb221fc497176110f647a8bac886f23dc5d6443582a22e3a1a0c341175d10ce19b8bae885b2c6c5d94429963e2eca213cb17176510865908bb2883f2c745d9441d96322eca1fcc1370bb507960048552839f31f447d415383ca054c6c28d7b0d4635f20bdcd3d0c8a34fa0a9c3f9039e359c6a98d5702a605ea17dc2f905f604a220acbab02c6050c0ba42cf8b320b3a206c9e718fa27b2202cdfb0ee637f2201c43102511006004853f0aa50f5e1eb8ce2839f073c6b743b7876e40521fec3b720250fe60e78d7082d305a468743ab8756347a1fbc8f917590fc678e834d1e3d0fbe72687e71c9d0fb67b089b71ec50fae72687ed1c9d0fa6501833513d2233c09543e79d12215474343e59cb639346068e4e87bf3c744a48f1e864b0c945d643db80020db41c8435d89862b5c5d7433d976210ec25d81d0831b06345d541d1892a307424641c98c12092a0c0c59111ed05fe304868c82bf16c42d9815d867a2eba0acc1350b0d037e1ef83db1779028678e835d1e3d002e1f283e701be05640bb8dab02ba07440e4800b02be05fc0c08d8b1af6363469e8d53014234fc6be864b1a1902866898d2b014234fc6be86771a39028669c8d251a6e35346af80a11ae507260e48d471aa6356a0e8cd5303a2357c6ba800b1b190f9e0ab8dd487cb375c6f341e782ae374a0bbc1e707ca073c6ba817703a235821f2cd89039e35bc6b38d871afa2fd46bd41cf82ee356c6a9417b82b6350a0bbc15b039235220adc1cf07ca0f9c0bb817b07ae056a1f3c1691a210f961d58d2087af0f5c66f85b519c10f5e5d783d719c216cc66f43d79756338402c8cde87973a540038e96878f3b540028ed687873b8c17e8ee487833e3c1708f90877f3f945638fe6876f40441c0900e876b40c40a8903283a740e4004903a83a307246a681d3075605fc69441c983a20ed40b481c8876b0eac69243b184d604ac46889e6875f2ecc149826b162d0eae68d860b1a390ea60408076874f0db4157839c874b280c0c4cbb3162e27a44678292830b2ecc58f8b2113020a4a021cbab030a010c0c443a3975a166450182a4874304cc09d8130873f2eb45018bad0b32233447b4391859a0be4154438f976625ac1bc428d91a60a321c6c5930e750e2e4a5895102650da61b4894917590e265398c7514e90e1e1b5836302610e165d784130707014c19b438196662eca1bfcbb314922c6c0678a7081771a4405d837d8d3a04ca1bdc1a5034e04a21bccb2f147e2c821bbc49d09462ef21bac47508ee04c21b7cbaf05c20d021b2c95712c204ca17ecbb111aa0bf45d740bb8d2202ec3464361841a04c21afc6b70d722efa1accaa715462a8455281330d621acc5df43559f9a2aa47e7435194960c3a1a7c77d0f062efa19fcbab175e0b0c26082a7066e06140328043026109ae4c1826a86772334095433593020cd2079cbad01e60cd646689e8866718bc4c189e886631fbc3f48bbe862f12e418b42e594060b92197c50b07290cb65fc818a865708c447c432786762eba16eca2905b90c8e7008e16863f39341088e4e862f0b4c1a140f78de60c5a05bc0b7019e04aa079cbad01e603dc47b429b909a180c3d0829a863b18bc4c189ee863722a456a8a9e86331774137431796a608cc18aca9718ee2a6a189c6d50d990b7642b82dc86232ec42468c2b09210ae65d884b905710c3e2468bb0860f3fe40a58ffa85db280c17643019ec20f8c7b14249903e09c412442f19e7a3d32173cf9b02823e72145d01b05cd09f65d688f912820a2c13e42ed8c5223244f782e9990e0a32161cbaf09820cea15fc64d0ca60b0c15f42a185424092173c2a120450b962a2862912ee27b2171caa315422efa170ca31082a2eba16fc6290cd90b765b88b9685b72d345a18bbe85b30b0c34942d7975a043c08988f485ab1cfc3a6873484a30944602824c859f207c313866c858b2eb4080810311e90b0e620869485832eac236846703150afe32686530d250ae6212848c81b31cd406c8732856f2a546468a988503031c14081328563188c2ed40e381c6037439842ad8db604ca155cbaf09820cf2140cbad0502044447a429996b60a62140c0c705010a9e5d584c104790a965d688f718f623d2151c9c1177d0a8680f814f2041035637a8a9281a7034c06a8730853f151450188c905190a761198b168537)) (q (ReplayFast.packedGroup 6 0x300421f40bb8112168c05d44238aa6108c5de4571897605140ba456f96a6148e59785228adb1cec62c8734830f061c5ff818e86c73c741b18f1e8ad72ebc2d88ad508c115a672682211c9d159e5d9879b16aa109a2b2cd7d0d4635ea28ecf41060214722b1c4c7147e0c522b0c6e10dbe07822afca3f098e29d22aec54513d9156e0b3827104a9156644581328aaf05a413e80350646055c2028dea8aab111c61684428aa70d1c1a48bbc8aa3233c4fd89e88a9f2eac138854d828e06322a5c27104ad15261f88f110a873bc477d411d8efa37ea08dc11b023a2a6a005c27d1bae150c00545099f4e29147d4427d9b3a1b846cf420184fa2ec20b4c1690b360802280c5010a122eb22a3cf8507fe3e0a2a1c17702a5150631d860307f1133e31f85a9099d041e0838a9a8a7b2204537453b8c7618fc09540a98d2602a434645378d3e1a845df45358266169405d45338d3617f434942b18c060ac2298c16704f20942297c3f7021610da296cbab00aa2eac264814702ca05d21ffca1307fe2eb214ac60905290a261448baa820f041c549452b8d4e1a945df4529975a08c4099888908b9148e51f842c8a430d4c09844fd84e213f228fc76b0265067e6fd819f1bf9141e72687f11c9d129e2028deb03f10546253850702a114767a2851b9eaa3d9a0adcd5302b5146679285179df63c42289cdfb0ef237f2288ce251c59143e72687f51c9d14360d681af02511426758888f1d65035e5aa86090392035c3eb4441888204aa281cf591ed502c605880ab08f5140675882bd1d6513fe13c84fd82ce093227dcfc51fa513e61e0839105420ff40e2828b03dd13de3878713025513d67168e4089e72ec425d84ea89e328b430485b10d19037653780dd14ed13be34d85ff0d2513a62748bb089db2eb42cc8ac3086d13ae5d88167061d13a60b384c1061d139e37a860916b61f4226ec81f09b902b605780ad0cd913961ae844289c727e450382e289c30d74260846089bf22141c644dd8e22204a26dc35d088513662fe869b0d31135e2c7815889ab0bdc263859308f9134e38c87170255134606580cd08f1133e2c881588193051422a40bd817a032434943138e2e0c4a266c5ed0d3619ba265ca41148604aa262c88108dd066652084c48327064c0cc8242898f2a945538132865b2eac196823c898b220c1c64403885e100a154c2af0551130e15982a8896f291c524812a89070ffc5028bac89030c047b5447f89420bbc22241fb9f563e1c0fd441b9eca3dd2204cf431ead0f9e7a18f5287af3c8479a41b5836a3c321e5cef71e190f1e77b8f1287870f2c1e143bf9ca6399a1dbce531cd90ed60f48e3c875738a471e43a99c52390a0abc1571c2d0e866ed8df4801f003c6f741f99bb637ba0f5c1c707ce3c8a0e3c1b5078e3c3a0dac1b5038e07ac0fc8eb8836b06d477c41c78742071c2418e7e87430dac2408e6886d707c423f8e5483e307a41eb8e3e83d307a41df8e2a83d3055c1da8e1882af00d40f88e02806b003c0f48df0801f075c0ab8ddc801b003c006813500a6097401a436386d6253c4a98363074103de03d807501ed0c6609b85f90631060e20d840882b7056c6b581830756360a0ebc15b03ae0ea46b64307860e0eda1e0c3c1076d12d67e48fd889673f2c7eb44af9f923f5a256cfb11f7d12ae7d88fbc89533dfc0ff449f9ebe3dc224ecf5d1ee1126e7af8f6e89333d747b744979e7a3d3a24acf191e59124e78d8f2c89233c6c797448f83ea3c0a0d4ce730351123673a81a88917392c72f44899c92397a243ce4b1cc107de7108e348017002c707415b83ee056c6a241f79a8235620e9d02903a507be81381d283cf40a481641c5a04e40b20a9c1531bed002e0a9800b1bf105de0e28dde82a7121c0f381f703de054c0bb8da8890f07146f24485838a37820e9d02b03a50a8680e82a0876f402c1db43fda00e0ff2183cfe3060d0f067f0830687233f7c1c841ff9f1a07fa0fecf8b03f90b9e7c482e707823e52173c2e71f410f9e78583c7836a3bd20facec303e907ce75f81f283db3aec0f643c39d6e07aa0dac1f907860f1c75a81b51d950f1e1e38ed887870f0c77341a99d0a06a20f1ce8303c5072e74081ca879739f40e341f9890607e41e58e7b07ce3a2a1e5c3cb1d31120e73284819ca211fe71d83d79c4e0efe70a83b59bfe07c66f681e982ae37620ebcd810305055e1d5815703e207a46d08d7f03ad055e0ab8dcc875735a41d4cd411aa905a666881688403333c0b441d38402074c1da903683a7074c81f420184020ea41da90348753074c81e4307860e3fdc1df8fec860f0c1c800439187223fd41df8fea87230c1c7ff41ff83fe0f047cc41ff85ce3e920fec1fd07823e5a0fec2e71f4507ee0fd83c11f2507ee1738f9e83eb07d40fd81b51da507ee1e38ee083eb0f0c77741f383e607d40da8ed083eb0f1c76f41f387863bb20f6c1ed03e606d476741f3878e3b720f6c3c31dd507ae0f581ed036a3b320f6c3c71db507ae1e18ee8835306a40f583e71d2507ae1e58ea083c707fc0f183e71d21078e1e58e9e839707f40e583e71d1d072e1e58e9c838f07ec0e383e71d19071e1e58e9a838b07140fa81531b4a07b20e2c1571ba1060e0c181f303d6078c6d1418382ae373a0b4c1cb075605a40e38183038a0f5a13ecfef06ba) (ReplayFast.packedGroup 6 0x11440ec428f899e2eb2048c66905de1624250850b07f6100c04c808106e2113c3058091109a14ec2d4828f0d1a0dbc101821d0ccd19a62678bac8ccf04bc0ed41d78aca075a2c7cbad0b1e233c501845a8ccb022404684c6899f233c26744e78c1226c2192c8330ffa093a013c84d09cd008e01380230649135e31984d6870f3c741c38f1e8cc702741e6451d8396395c735436d86da04a21e7c05b02610f361e68c23079d140628e85ea806f0e5401b839c839714040e5436b8a020daa0f1c50103c51236280848c835314040d441c78a02071a0dac501036907ae28081ea8cc32c9429b465f8c52280c4f9465d81260f52239c14708e519664f58651990e27ba176ca2705d9193e260831087db0fb47a845119cb60f941f785108c9b37ec3c08dfc8c973c744a98f1e89e3213427844a5894a2b145d646499526322454a46479446190a290c84d0dea1f7223dcf1d1e3e0284290447788f611dc018835d0865190e29d812b119e27ba320c005026518fe10581de8883077c0ed8833011619aa155c07500f61c3c36a86ef0881083e5d78203055508261078209177905765d7834117ae057231ecf1d06ca3c7a31cc76b08a518de5d784c900ae10ca318c373084d18b65d5827102ce0962312c55918761332280ce79106639da0a9c50102a6188c6f9415382a63822311cdfb1bfa37ac6018de88c433ccc1b98f30888312dc22040a986ba12e454d40398c1202a2019cbb3147e1072017c13106c2021c0198039005e02ca30fc627102518767b38f6907da3d441f342a393760a8a2e5c76b0db61ce22bdc82905c515662f6869b0ce112b659784c70abe164436d855883c3077c5f081e0833b25ac2564195832a0674121454b87362f841ce424f849e2fbc12a44ad965e1072245c58b0621121e24584871c9a393c7228c0d1c71030633680c10cd510765d9841d18de1082255c1670a950b7609682dc815f02bc055869483ff07fc25641ed83fe12aa0e5c1cb03d914060a98e0a895b15ec25642e78af63eea0fac2e71eca3de20f9c1f30a0207d4782459d83e63c022bec1f31dfd0b9e173857c83fb3df40fe458b86ba2ec2134c2690b150cde18a8baf15362a5c56c81b1066d0cfe2ce833e8b6b2ecc0d985468ae70bec09484030b9515c62da8bb0899f1c4c26740bb810a02ea2b7c1630ae1137e2b78bb288ff290426f437988fe2ec2154c2f308720aa2159c42f06da0acc1bc40c9887603220c3c18717550fee2b98bb082a30fec0a8461b897e09ec200419992d2066208ec11d1bf90e8613e83a08c0f1794137c60704dd18664ff862913d9185e20f86158a8a2ec2309cb51084118465aa841e8c1f10e421d81288c1b0a4c2b74605965e2eca26ec635107e1e6c26e4523976625945a885228bf32ecc52285f796a208d22facbb1044e128422345f39ef607f2226c055089917c6130825b177916ce55288a1152d0f0e06180c502510d6e44684ec86af0f0c255405986ae0d6c5de403180b216cc5d5402f805e00c40ee45ef9ece17ae2be8f7705cd06866fd834f1bf900ee6fd81a11bf900e601b803b03b900ce019803903b917a63378c3b0ce1147e3b7851e86cf2104409435b9e3a0d6c78f43579e3e3c741ab836708372ebc1ef8bac86d33c746108f1e86b70da41ad8bae83f7106c0fd433b919e0cea2f3c057175516ee5d581670b75178e513868c8bc318dc69f85651aa6075a034c0690261177e71c83ef1c82395a2edc9f118a6279a2ecca1f175d0d8610583608497181c3d0824a8baf25d44bc812a8bab393472783eb0fee2efa1f2ce5d07ca38e472045d3975e0bbc0dd45d1947e131c54d45cf92ee288c20645cd975e057460a83268b970b341b684c286b32d441ac45c98b5e1c4c2e3c58d02b11716283850f0265170e50185990cd9161e2c389e68b83120c4f645bf9ef63f140fe85bd8af63ee22ddc4c102e916e615a81308b6f30441cc45b5898211fa064c16301910f4e1e98c1507a10af615e888f175916b602b82c28b4306c4169859f953a317c54b45839756160c2cecbaf1756013c260832700520a9a2c8cb2f147e16222c5c32704ce0d740d88a928b1329c462c8a7688df229c23741bf837e287c2c3c8d3076116165d5818b17aa06322c1c057067d131646684c48a7b04ac25b853c8b033c1c5d78f251e4e0f7c77983ca8a8f2d4c2134509882602741e6437d8d360df227ccbb316a60612254c69118961a52168c8c9140627aa025c1d900960772154c36d05a20aa2242cac71586110c1778bac80b301642da8bae853b2ecc5a9829c87270e4c61183948403080427c43c38a8e12a20fdc5090a8e07ea173c54705cd09f613e848486d714041e141ed8a0207b20b4c27d02d20dac73641f38a0207ca247c501091d05de13e817682a709f40a941c784fa14040b481c6836b05a413e850103690ed613e8169076907c613e816903e107ae0b4827d0a0207ac79a400f82d209f4007457f82d209f41b58e6682af09f40b48156806b09f40b4803483af09f40b481d682b709f40b4815a83d309f40b481e91c8507de00581f6878308041e0430784020c1a1c8c201072112b628484ac8957142425541fd8a8e07f20ffc5471f0207fa2bec5091f5915ee2848fae8af318b4318812a8aef284421a416582c20594094457582da05bc0944573888a))) (q (q (ReplayFast.packedGroup 6 0x17b42f446cb975a0cec27646c987720ecc21941b995422a8c0dc46c78062015c34644a787421a1c25382668d8b013c1a585cc82c7058c09446c39cae078a360ca9d18c22a622b7c57d0add16562ca869d0cd91afe419866c86bb0d745d846bd9e5208821dacd531ace0ed42b286bb81a20fbc10b46b987be3bca35bc88d12011ad65d78f0707be19ba359c47b027618f2358cbaf1e120fc434444b78b62178a0f3c4b70839074e0f381d28d5f27fc10e456b975e22a4516856a85c30b8416c41fd9ece07f2347c59d1e29132e347863c898b132c262812a8d5b17b44da89a083270d5c0c945ad9e122ebc77e836b1e223bc41f88680843b18a42d641ef96a208720e2c1c503dd1aae37a848c8d53056c0fc456f9e2a154e7948320891f3bc41b5448d96b622a432441df9c4a38b41d481de88573d6c7b5436b878e1a041db83df1e120f2a10bce2503e20344104836a842b085c10a8552856301f403982b0855701fc3cf82aa85bb10ac0d682dc83e712340f941a9835207ca208c48d091d0a860d4848e83cf0a840f341c585420712110c221082111de1108f4a864308847a4415382a60c820f1ce7103c5099e7038266845f08bc5d841bd837a11da0cec19d17650c960d9832489af233c26b440b8ade2eaa189c79714861bcc189436b88160daa353c0870165072e72b81d882d305a40e541938be63f047d9835503251a9619183a88a37146c0fe43b79e4e0eda34bc3ef1cad1a3e09e847a817702ec099468b85ce3f12325cef3175a2ebc78483f10cdd122e78e8f1f0c96122a2c0c5a509510da61db83690b011a26788868083bf077c18f8e5680d339bc0f14029805201a2343ce0504cd1a1604a82068d033c941db41b98372131a175c34505d519fe1918e2e87af0c8c1d543bf877e0f5a33ecefd1e2119ee79283b71e890d4e78e83531e3d177e2ab80050b89077e7178e390bbe39040ef45199cd6072a1dacd531ace15941da44fb8a320eda0c9c4af0b7a13ec0c946798b2a0fda33bc76b0db61cda33acf471eaa0c047b341b5836a071c1eb867187e23bc2337c3cb07ad19a64458a7885630a4c1584665945a18243494621825a115223ec5930d3a11f22f2c2f10bc909b6136825b04a9186651482e28bcb12641ab45ad944e27ba28ccf09175e2eb477983f10a31156e0d1855a8b1f14cc29a457f8bca0ac203bc88b00ed12f634d84bc8aaf393405b8e4e897b131c54e8315113e1bb409944b18dda0c520f5c13b0265033e06781eb0cdd125e0da83d68917253c09943fd8dee0c52145c3fd051511764ff8963040318a451189ee82f7258c5118618812302440bd85568327064c10043d78c420f5a0b4c17b012205a2208c621092d0bc631082f0836b05ec04881b4876b05ec04883b483e305ec04881f0801f05ec007440b82f602442bf415782f602440ab403582f600d20adc17b02b50c8e048832283d302440bd81e883ef02440fb400b8122002c7108e368543064c150428b83260a2a1dbc6211e6d0c860488e1c84cf024470d42218c423ce210ec8a9153907ae1ff8320838f0244310817b038e0f5c0ca81ea84130c7c71c41df9cb238941d541d9876e072a0d5c41103c9065678383691e11064e80b8b5d2031054672383e4822716b45d741018326065406f40cf8cde30f433940b78442087409840919c2206cc709408f8b7a3f12024c8d111a604aa011cbb31762040401181030092163c5018113119a0a4a03bcaa514ed0126080802300921b845528ac314f101260808091020a040c03b878b0046023c55281b7158606c444d8a7908422de45d7845b0566033c17784a10356280c2cc8901119e279409580b7026e19ac2ba8833088e2de42178baf05de1284285866903b2077c0a8834b0102100c01f8049097a12c4133810788160822047c103020a227c0db40238202116c5d6802309422ec2011c07702060404083878b020202440d586710046082c332850b03b602045d68bb105de19d45bc8bb1052604d40474107975e11741c68292811f0acc11740238a1619c43c580910cea1e845bc8bad17620bbc0d58005004600bc0988107010e2ec40d5835d091610fc0b7822d0806023c1b8844e820f1bd40834675811a022444d84c70b3d0efe1e580d1877e0daa011cbad05760bbc011834b0cea2b542e480d08ceb1bd4083835d0b9919c603b84208cd300141b0802f0cca077a068c10701a204aa03bc78b00ed0ca63198a03119e27aa109c2bb065101de10980910202116c3cf8bb102061284135845d05de01dc37a81068b9318cc46985c8845f100c2ba844680ef04d4285837303560d741fd8403010201dc22881d9045e08b424545af87ce07ea22ecbaf15aa227c46985af0431116e55285888427260408181010b1e0a4a089cbad08ba30fc22d41038206044c2cf41159c9a084c7274105820a04542cf4667858a167a332c08d01121b8409784c714e1182e25284428b172ebc26082ef0865049e096812683af232417e84e9175d043e0bd81d682030404087859e851f15f478a40918dea041c56a858b0cca167c0488bb2842f080c10b85528123040444d81b10f3e1e2c14981b3026a2ec45d786f501220a3c5d7860b175e2ec4600822f0b1204d45d8850b06f2100c040845103b1182e5d882ef0b120c44250850b056608b41fd85750102) (ReplayFast.packedGroup 6 0x2eba08cc601136a26c208bcbb105f60c3a085cbab031a2f640c740e58a2607ac0cb40cb8f360d9a05cc2cb07ba0f42057c5d708dd0296155812a8147105c200406f975e104c1698636800f25dc50f88d30a7627bc51f81bf1ee62ddc5d88b7916d62dc4241853b05da3bcc5d688d31152287c4bb813502b2028c0528171015e02e408b800711a60bb45d6853b037e2dc45b58b7902b2028c0528bb102e202bc05c8a1f05de24543898bb111522eac270827900ae07040ba40079e0e11841ae8ad503a22eac13c872b0a621784061819113fe001c113803d01e205d2003cad51bd6129c5a88bb106ba07445d5853104f23f6c45484e50946375c0fc80e51cc605dc0058e33090e0a847a09003175609e455182e305ee06840038829064619cc717808b1c8e0f94034857d1e2a1244178810b007a0f0c031805d055e0e6c1c0806f085a06cc12780cb00b2105c1d681e481973ca419080cb1e8a1a047888efb0a3207540ef410b81e205d2072ca970dee03c40ba40cb9f663d6c24f86fd032502e64548a1f16a225dc49f823706ba2b540e88bab04f2015c0ba823d0dee11b42d98315154e2a8c17b84e313f20d3c414845f0ce602e409940af823225dc5a88a1f115214ec0ac80a5019606fc5d8817116f22dac5b882ed175a234c03c807309ee2eac270844305de118422c8acd022e03940858c590e4a1824254811f136202bc0dc8111024204ca085cb710c1212a4057810a82430cc422940e5822e2de45b58b71143e2d444bb84491152032c30484a913621a34057811101ca04cc5df86ed155e0c5208fcb5112ee182425486ed136204441be410b8cc2042a08cc1bf17620bb45d68159014a234c4548a1f0a7612842528b6b16e2046450f853b037e056405282ed175a2ec445484a1094a25dc5a880cb01462dc408f853b143e1824057411f8216182425489b10cc2044408f81330db6196c3984119927e2b344bb8b51143e22a40658609095226c4346811901ca2efc4de81210d3a157e30881328217131c2c4855f02160ab2395c40301860942394c8550c121a320acc53b11a616ac2c68158837f14ec03a8073037d1c8e0d984268e4311b40ba453b80f201d429d46a78dee1bd42dd46958c020a8c4d840b9818e02e44d845478bd60d461808f6683831bdc0b384eb06a211b40e040cb8a8e17fc0658694812b0254353471f86ba111238ec4d30e6515365d8843b061d101e5d584bb0a990f4e2cd867283b7142c0ed40cd8032004c1b9824307a502fe06680bf0fa50ffe3148a2305b105de0a98dd702ed05a61ff840682c7058c5d5415782ae05a2050c0a1175d1c0e40f87028da71b4c5d5446f948211ba0d2c4c903490d4e1a98bae8cbf197c5d746df8dbe2eaa362c6c5175d1c0617e87008a83260c2a041278862049a38dc087072d184e3098bb28e2f005c00981968e2b007400c81968bbb2ecc5a983ae85a31774168448f891e2eb2388c4a107f51c3e5a982ab075d10d65608b2908691c365d884a1045d1c2e51f86128bd31a6c2f4466196521982384c6db02e51c1e02f803d02510f3e6458426873306341cc83ce886b20c421a45f58d3602e434a442f885e17d2382c17d08bd1c0e419855a8c231b6c2af439586fa04cc2ff8694855f0abc1ca439d809e08f20edc08703b504fe5d58167098209c4196818d009e04fa1ccc18d004a05d219cc08707c20e6201bcbaf0992015c19c8636805300dc014839c8acf2ecc5bb89770c22322c2b3419197620cf421c812882cb04a40b2805503211c060d8891b0865084e5d684a104251bfe17e82ef043a2eba37ec3011ed510a61c08428888f2ec425284468c8f01e403980750c8d11be440846e8a831e842a046fb97661e2c5a982348da32b54324416982d21462105c20b0da11be6060851e8d6b02041cb45b98906090c1cb839d010e16e2356c1470506081a355c03108c11a5e119812b04d60e322dbc843047511365d584c100ae1b7a19ccc1b06710976094825d02ca11321cbc5b7072d14467168e470a211a4656a86aa837700c42d881ba87b3213431485b10bc507a629383d882d3043c13e8df30d0e38bc0f4869702d1194650686ac8bf7131c0dc85a50d21151e51685ff13610dee201837a88932ec421284bb0891113e77886b485a317ec1fc419f8102113a0cbcdfb1bfa10145d5819f032d08265d9879b0a8d076632882d082d3043c13e8df30d0e07e419181df1c4a07c40b4820903b1165e2cb856c8cbf104c0dd43278676197a032c32700ca10ca378c8a713611ba6445845a8dcf21043cd861e8dcb0df42f44353868a0d4a371c2f1093108561a2834b042904fe09f81308d9f144c32681328b5b134c36743898db62a9c1c44215843608521a9c2c70681028634085ad06a602842ab80d08dbf0a0c20a46dd8ef2114a1adcbad141a0d6c5d6443f894a10fa03bc4c714ea01dc15641ab8a4a06aa0d2c5270db9049e0d281268dbb0b4c239437b82520dec09346d9941a166415241e797662cbc0f3461f903e187a13bcac30daa292413b461197661e6c308416382c604a402a8258832f065c0984359976625941ac4181975a233c0c046d78262080c02783428da70a0c12c416382d6058a10dc21f043604c2368c13f040d1b3e36a8732894f375c25346cd9fb60e422f6c92d124a1b0226ac4d505ee)) (q (ReplayFast.packedGroup 6 0x7de0fb84868783400c1e04307a0060c1a145d00305150fe604583f8831f2ddc5d9410b8216063a200c57717650fde1fb8bac834f10045d5407f80fa01fa0cfc1a7033d15562aa8bb08b0b188c5d840918742024226dc15509b515e635284968743043c1d044bf8af2171a22bc2f109350f4e5d68ef107a508c65018230831f16140c7835d0d55105e2d2869d082d08665d7845718fe086223ac4bf014511ce2128527059611d423946f98df203421e9cefb07a5096601885b104b1171e09584d30b8d16be289864d0b5d190650c89f713d512067a88480834b0dd40d24481890206547ac459d9ea20c0424c41958b3a065423b44979e0e2ebc34785ea870f1a8c25443699dfa3c441b440978d72125a046ce4f0fe2393200ec01d00360e1a041c083010a106a00ac08d012e106a009c013002a0e1a2f5c5530d7219e22d7c641032d0f1e778848f078e11da23dc47b0bd502ae7a083010b5d029e05580a708791c4608684e68a5714ac349470b81a604ca37ec3b71e89061e01886f70eb2061a377c68108ed0fde504894307ed1a9634783208cf33bec33c467f8cfe1a9233cc5830ddd036606c832a8adf0fc42b74037975e0b4c20980368a93138c33643218aa615241904675863e147231ece250dd50d461a885ea8b970da424745979586172c28f8597026518465d784b90cf10fbe1f78e250a2115fe77d857e8a4b18a42e7432b975a0304195448b9dfa0f1a06acb5301a90d46308835086db0dc41b64257890627ba129c2571802094a051c525014511ce25d847288f73d4433a441b8c7a122c5d683f1175d0e1e23d838708351bee35e8195044103ee07d84328cc70b4c29384130cc51be607283d68ddf154c1908195832a3c42376c9991e81067e04d8371033d19663148a030cb11a1e50182008c47109425c82ef0e2100965d581670a9e009431642678062197a087c10f0d0e099c31181f88cd304cc26386688aef2d4c2bb46eb8d4a147428c86e7863e18e236ccbab00ae09e402146d19bae07e2007cd670aca003a35dcdd707551ac65678abb02951aa65d782fb00dd14ee5d582790a751a2651186c68cf30b4c20983828ce701a42944383975e0bec1c18128829f053c4e089bd0265193e0fc83d68c7338e41eb44678db618e2223c44708ce124a322cbad0b32280c1fb415b82b61a1c13386230d5106a60fb81a886433cac19044779e5611da110cf2b044116767948476890b167424245838b3a3c5a2bec57d090915fe2be8f1683c739640f145199cb214620bbc1771c65002e0bb800a82a7054c71844e182a638ca1d4c1530015024604883a8875702441d543a1812238ba087c10f074109f6087827c82b7056c1d044598b062eca03fc07f08b113765bb84dc894f18a427042a7854e2eaa13fc70b1765006600c84a6837306e45d840a384fe028a27dc2790e5103364bb80cc8143028427d42c792e615fa00bc2c7002d18fe522872288df23344ba846e899b28fc37d41a9890e13340d443ef9c720fbc1ee45218c122d6c290463b82a6002c7198486889307c435d436586ca1122227c44f175911862308bae8c3b229454f461188121872305c2fd13dd0d467a0840906a103062cc80c086d31ac41b48680812b08341f080948c03191431a824c8ab72ddc5bc855b1761179e5d9878b12d6137a1e5c6f50da10ede34083b7032a0f2a2f0c0d10b1f1c5c32685de8393213437781c8896f18ec30184b68b1b288c0bf457f8f4215fa0a2cbab04f2051412844e796b6139a197c081065d0a9e02b82a68b072d542bbc293084d15b656183888a8b07142a281d28a772eac02b85ba8a533c245d78485092a19c42be450784d60a72270c84d09c10ba65d782cd0a0d0876174821c89b3213426c450785f210ca270c5b1144e136215acbab1bd2101415a44cd8a2201a2264c6f90e690cce5018332894f004c00d802e894b090c38d8130893f0bbc36244938c162ec206eca0d111a13342ca80dd026505165d58145078512462c6856c890b124424981951e29118602b84c1086511665d78a27114a01242304449857a10f20fcc10f03f1105e3048a2d0d3110060a382c887cb2eb450188c907c908c61188bac87cb2eb4283850f046308c433c8528856b37cc3434017803a005c15a42df86fa0b7a1efc1b30f3609521eece451cb50f4e5d78f0707be1a221e8cef3061a3bc20bfc84d02fd0f3626986e681cb193407243ad8c1e007c12c425f88ce1c82077c20906261b9c38c826a80432eac5d7841300ae10cc12f802081d703ac07783cc8737291437b846d152d0bae26386c0856b090c15a82ea856f2a9c37582b6850f25b42bf41b7954a2a9c2c74105850e2ca42bb41039142041408181b686cf00c412c8bb085930b245d543318dea179c35343239756051602b8bab028a0b262648174855f166439840af82560cec057425f807a05d211ec439078508de3508a1b0d25088e018835d0eb605d20f5c35d02e9064e501819283cb1304242412f89c60a32030c12f0c7d008603080210251077e121839683ab04bc23140cf87a6033a0e0c155061d06fe4c1898109a506e6177864e82d7128412f4051975605ac02886d283270cec4f54191803600745d782ef04060b2425c815c831b1b645d6417185fa0d6a0accbab0b461dbc111412197620bec274411f8b06) (q (ReplayFast.packedGroup 6 0x2ebc1cf8bad14062b0c2cc809903560bf417c84ed0a5e15d42cb84f683572ebc1698413176612e41cf8bad14062b0c2cc865f06820e14018860f0e8607041c1867709ae0f6c18c836482c71d0c126823d061d02b65018ac30b32165c3008285018202b4156414580da10d45d98977073e2eb45d5810702ce2ebc0a282f9087213a2083c615053a1162036c435175e12e45d98977073e2eb45018ac30b3218a43438a2305a60bf40368bab0c12163415583ff02be190c13786530bda22244ab843c80db2eb45d989770d0e14945b886150c5210d45d78a03158616640b383eb03ae291403681c904e21c0c16785ed039e222421e858912aa1982036cbad176625dc34385250c2a075c21c8a45099a10d45d783eb1f660bf450181670aaa3c247788e631bae354c6b383f31df63c4425c874304fa389416a82a102a6043c28880690afa0a3c2a18fdb0c8e15947b9839f1bd60ed40ca85e106ae01b471c8b550ac60a4c7a3823508562cbc2f98f410a8e0caa036c61502ce09b416984b904e2051c293852d080e156c27e816303560db403682610056037c103810703d10e7e5d68ac311020e7a27bcac30b322ecc14284c914a6299427b87a10469107e645841e886b2eb44648bb312ee280c10042658a2a1414132441b942210d21afcf111de2354c13e8e2505aa0a840a9810f0a2201a42be86fb076a06547d983550d7e3ecc5d98a3f06aa3bc45d68d531e821ca44b28b2f111a1944374856d1e8e106c367835e8d7f3d143944291852204aa24ecef1175a16bc35f439186aa3d445d98fb30aee0f042a2828b07223f4c24e8fb50a0222342c845518c522ecc4b58551058e079a35fc4cb06bd1ace34587250c2a12ca342c3550e5d141e2838bb28047008c11a44cd97662cc4266451b9ea20c0428d4667885617ca2a3c4090a8d10ae180842a8bc30c0424d42b19c4a354c15844b1954e12c2041c4130106132c263809307c216841ea45ad86b63d02277ca2309dd15a640f8bad14062b0c2cc85ad0d950f965228076877f15a41df42a5975a2b0c2cc80c10b2a0a9426388890e160c521e3cef1078e065406883e501410b465d68a030c5203042ca84c71586166433385ec85230a4c14882d08ac7359c6eb8e251aa60eac0e343339c4a375c71c83ab0bc2085a079c3190ac503665d685990c6a280c5bb80f3103e232406c833309a5181e22081dd0dc21ce22f6c2df0db60a12262c4091e8209dc26240e785562eb4267826b1406039a2e7caa115461cac0db4437975a280c0eb84368b2f20cc40f824e8993280c56185990b2e13243198318898b2eb41ad86070675039e14d86cb0256039c26245cb9aa6359c35d4581878614c2243c12d035a11521f9cd530aca00d2194c69d0b0103665d6859901b1087e46485ed01ee176c194826a834b08340d240b3810e087c1f980b2841b149c0d18271028e083434240359c4a375c0878e2d012200d4243450f8c2a06e40b38bb087d718a42e7861507d5121e28e85691c4a1bac28e83bf8a1e16ba1dac6810b96007400a80e5042d071e7788bad1e122ebc0e387170e2a144c32685df0d660efa0e3cd671e120ed40e340a19e12146428b80a087d72ec426081670622321c17e868682fb393472783eb0b8a1fdc0be43e9818a09421afc2170cdd0b560a9848685633bc477d86e6853b01d4039863307d1092e03d879f05390726426862912ee18240e4858d07fe092c158865305a90b3e2cc82cf0d7e09520e4ca0312ee072419d8200833f02642b9402f833e15ca001c00306be20cc01746e7891e159422441c79aa6071a0e4c79f0391071e712866f003a004c2ab81c68643154c190801d0026155c28e464f9bd2193c5d541c78aca071a007cd53001d150e35e86fb07e2150a2f5c733175d02367838baf00d20a3c2f585530a3a02341b141e38d861b9c0f1464f9bae1014327436986d23d12357cbab15aa1bd4144465592d6195435747478dea1d1617b83148e8705b42a6474196d62dc45df473f841a076a32ac2c7009106365d6888d158606322a0c5410c06195434c473d947e08222e3cfb70b7a0d5417385c68d570bb4779462f871a229452c8a9e88b32de44bb84590526322c30b44b385ce1aaa04bcf07175e025c0e3432b9f6a16f425940a58b92029213ac5c9175a166456188c914060a1436d82750c5e0caa259c3550aee12ca39dc5b10c52289c2f4431985560c6239cc83305091cde3d082930beb22941198ad501a917a62fa85e88e6b0264113473397561bd456a85b1109a0a2218cc3190255188620186f70c411ca61808728856b09f415a472f8be607fc173868b09670f047e984b30a89185e5d9897716aa185a2fdcf51060217ea38dc28b0a890da61b483d2864709e419146a59df6167424086a48bf7126438d4039944600e223cc83b08f114ae5518aa10a5617ea1cec101073a090a396cdd7021d14ae2fe852a8e5720ec4298bbe8e370d5c38d46ab87821aaa394c49b08561a920adcdd702b51c9625a85c68e37140c38d47239f6a1272390cf07175e125435c857c8e3712bc2f983c1011e1aae0e98fd309651a961ab85f30c4712bc04785c787823f4c0e284b387220a2a0facf6703e90b9e17384b28b7b0b9c7e345778b7a12ca24ec5bd1f8d12267ac849c87530ea424444878752121a005c00b090d) (ReplayFast.packedGroup 6 0xc6b38bad053e3c246a98deb0aca3bc41f98efb1e220ed47b9827d1c4a054c087851100d20a3c24085f305aa0a842be86fb0b3a07fc02583551f8211dc31486151ea2280c2cc809510663f6c2fd86851f6611ec280850b0ab2006424e40959de2375c6a983f31df609f47128153021e1444034828f0aca3c441da848105aa0a842be86fb0b3a18a47b98bad1406170c0608fdb0d461a1404a849d08f5026e71c85510b96071c7a0850107ce0c040fd8fb70b7a0d547ed84b281072ecc51f8bad15860e8c10f802f14b218cc27c406d975630045d68323053e0264354404b975618a42b284c11bd63dcc7a88bad140616646a98025041a01b47d98fdb065611ec28085590939000e0018bb0805f2eb450188c90c8a24440ec400397662eb404d802f1766039c7788e631aa609f42668e2502a6375c087851100d22ecc5d682ed1e120a3c7b9802f099e10140018021073e0b54150857d1c5a198c04c8fc106aa28fc7ed804b1766008401780030cc628fc3818b5305a1012e6f481f90c7a3bec2a18f110096165c0b6816f0aea067c1b682cd1f6614243528b5d0d020c64041409b85da2eba025ca3f175a133c3148a031586166414285c30bda0b4436a86830d3e1a84444826b081a10f45b5895505b500be5d68bb300062eac0b386290b2e170c5d5853104f20bb407880f50d062ebc2dd86590982075c174803d0b01000e5d88bad1766012c0538bb301ce029c20280211cc6354c13e84cd1c4a054c6eb810f0a2201a46b383f31de23bec2c182d5054215f437d859d1766000c7e083551fb600bc7848f730136029c5d98a3f0e062d4c168409b9bd20ac405a848108f61cba025c2ed175d00be5d68a031586232439d8ad50c8a08c448582b680073bc42668e631ace375c6a983f31df6008413e8e2502a6043c28880690b06029c2028565000612e45d684cf0c520e7c5018ac30b3209c4381814704ea0a1433585ed0b2a1b8436d86d50502073c44482c50a5e0324095846b086e0bf409b8957087217340bc8164800737a410b848f09020b54150857d0df616747b985f303fe2ecc5d682ed1e12149c26786291ea20e7c5018ac30b320c047ed8a3f016a11ec056832b0b8e05b40b781551f6607ec1b68573005e19dc28583e7026e020404d822d1e8204ac02580b9165e156436a80030cd102d65d984cd147e354c6eb8d67080a15947318217175a133c1cf8a0315861664778866f002a2d4c14983190bda08d4265883307020062056cfdb06023d4423d80ac814f00847318d5304fa133471281531bae043c28880691ace0fcc7788efb0b060b54150857d0df616742b28f51175637ac0538fc106aa02d426680a706aa3f046f580211cc6354c13e8e2502a6375c087851100d2359c1f98ef11df6160c16a82a10afa1bec2ce856517662eb40698bab0982029c7e081671bd600847318d5304fa133471281531bae043c28880691ace0fcc7788efb0b060b54150857d0df6167431485651ea22eb45018bb30e0603042ca84c71ee60bb47848f11076a12042f981ff1fb61a141c8850102e20c42069ce390666123c2408f7305da17cc2b181ff08f63f6c35940b5975e0f4c0c684811e820c047a2851b1eaa07fc05a8bad0b322b0c46483f70c8a280c14b8bb3147e059c31482710e060b3c152869f16862d3416d8b6b020902d6199844f1fb60f9c0fa86b2814f2eb45d980d3176613345d58ef11cc6359c6eb8d5307e63bec010827d1c4a054c087851100d2160c2b28deb014e0ccc24784811c72059c16a82a10afa1bec2ce8f51175a3dcc176856308f602d2069c2ed175d02d67b985f303fe0c047ed80ad8656171c7d981fb05720f9c17e85ac814f2eac25d8167099a37ac0108e631aa609f471281531bae043c28880691ace0fcc7788efb0b060b54150857d0df616743148565175a280c561859904e21c0c106854f059e03042ca85af042e123c24080a7175612ec0128bad140618a4381859501823dcc2f981ff098e01b47ed8390814f2ebc464823102861b6c07180d30db901b621281a480432ec45d98977073e2eb40108615053a1162010cbb30042039c73184cd086a01b401080a717662d4451f8baf12ee0e7c5d68a03175614ec0b384c100ae18a437b83a50b2e2dac5b885c305ee2a5c20989ab0e0227ba053ce251aa6375c0878e2d1c7239041aa8fc11de209f40a9851100d23c241478baf05aa0a842be8bad15862ecc6b3856501ce0fcc1d58fdb175637ac77d854301420f1c1f581c71f663d1c2f0842b03da188c18084c503f900865d9806d16a228fc5d681070042040c0a28bad119e09cc5d98b51099a28fc4bb839f14062b0c2cc82ab0dea1004149831902562dac5b889e5046a147c13780b507f20e04592860704221f7441c80ad02aa19dc26481730266194c53280a70e0902b61cf8bad14062b0c2cc8597015a13dc21e4145975a2ecc4bb8a03040100860838273086a2ebc5d68bab089a059c26085310b02030c0a281d700be00820a2cbb312ee2eb45018200820f2ecc0368b51147e0e7c5d68a23020e0b4426782ab0c1204ac15f826e820f3bc42668e631bae354c6b383f31df62eb45d98fdb0aca01b47e0827d1c4a054c087851100d210d4784828f175e2eac6f583eb1ee60d7a036cbb312ee0e7c5d6810717662d540a2806d086a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec40b38f511aa6050c2a2828b028a023c3918fc10bde09647aa84a902c61a6c039418197662cbc51f8b530c5225ac11a81990f861f242d585e280232ec4008858081073dcc1aa8bb317620bb47798143051e15142a9818080ff2ecc56a8a3f0b9201fc5a986f5055613740d3826b036a18545b5808300fa037439b84b1062a1d1c18c85a70b261dbc11a8a5514b6117c398838b0af5020e5d880030552020a0dacbb316a628fc200862f09f106665d981990c1901fe56a8bb30b6201fc1ec8603014901de3148a3f1762000c4ff896b165e01dc37f855d088d06561ab84af0042050c2f981950a8906867aa85ef034218540cf41ab85ce05260a281490e35069e427823a834b17bc0ff819f8d1612d40a1819f03a500be034802e80232ec40018011085d00265a6800883030a2c010818083431a2c25a8143038a067e145835502890656046828a831b14742c7817881e71ba4258813281bb172437a8b5301e502c651f8b2f0dd227fc31486251756166456184cf0a7a0cec35b80dd0abe1c9c05841899762000c17781839762059c0f283e509d106062f9808d811e0512017c497005e0232005c00b02ef1cb40bb417f8aca359c38a8d531bae085a0bcc67f0cea18e428c41719756015c31b84710591004e00e80130aad04267a8830102120fc408a409b881210ac04d41099e0e2ebc08481150d72145a0b7c08b027105b613e815b09c2375c0824169804216fa0b2c48b0df904e631486e4820f041c1f6813882c73c1c1b441618bde122c37e8f5482ab0c040834039909a18a401c84ef0a3e1c2409941519372068203acbb300ea092a03ec07900fa17d20a6cbab02c20c8a0a4cfd3060d05167e986cc82873f6c1e041398442122208ac6bd093104261108498820f088424d410587420542081c3b708ed03fe3408f46812f06d404b40ed82c62ec2073c7431761038e0f9872081b301a40d487208123375c04840d38bae287c02489e681931bdc0f540c1809212fa05cc5eb0006059c25d81d10872020a05acd531ace00d2029cbb101320aa402940ab834226ec36740a78b5205fa050c271034d014e17784b9082615d43a18443078604a4029800d06160c5a04ac76f0b26117a041c003010617aa049c5b1144e18a442682ab0b9209ac1d88541038501ee2bc807b0cf101ae5d884bb0942109403583fa81072ec40b3833d0b0101ee3558f0880e7375c7128deb17561124199820d0b5d01c65d884bb02ce10940e8406d8b260b7a035c2dd0e69018e5ad84b0805f045428e4003899a000a014cbb3147e17da010cf510602140a001cbb300062ebc1768bac8007008400181a301cd00865d88003175600a42608bad111a280c0d98ac306b6060417e8167050e008419d8615062209da014cbb1175613040178003048e2eb412081af035a0bec24980290472015c12286350826280c2cc881f0cda036419f8093021203fa017cbb11756130401481670db2000c0d781ad05f614ec0d1827900ae104c0d98bad158600bc30a806d0a7205240418a3f16a60534161833f085218c40c1833900d605a2017c4c100ae104c29885810c5600bc174402980e6000c1238deb00e600a41808f511e823bc46a9827d1c4a0b540a9872d0a22104473180690afa0bc424c8e2d0006068c71c8e4100e2146477d86790a06000c0d18e630aca359c7a080291de22eb46a9833306d63d1428d81ff17622eb430a8003034638e4731856500523d4414f8f730ac614040318fb70b7a0d547ed84b280e72eac001809516ee0e7c1e681ad035e048403d8073148a177204ac02906023d4477880951e12354c13e8e2502a637ac39685111cc601a41478f411c5a000c0d18e391c820c8428182d5082215f4178849900e202847a2851b03fe3d542b2856307ce07d47b980631fb6171a04ac2ed175901c62b285ca80c73d4405540298ace00a202ecbb3083e109a014c0030366068c01380b5000606cc0d180ad17562ecc5d88167035e06b417d84c1012a02e429d8279054e1b6409085810886029c2fc806300ba017c0a48381165e11840ae814d081e00a40c1807102d102e66a9827d1c4a0b547788e630542054c5d58deb0e5a1444034857d000606cc0d181af035a2ecc5aa897717620254784828f1c7238b472085651ace1aec28c85431df602840ca8bad14460b940908a45085a2cbc2f083eb1f663d047a2842b03da3f6c7b985f30656158c2a340b5975a2ebc1768bb2815b2ecc4bb8b550c2a0f3c30b40a79762048421c858081370c040fe4095975a0bb45d9404b8e7a2eca010cbb312d60a1c0f3400380062ecc51f8b530f3608d45d68a0316ee18d419a820913062eb42b48599103e2b0c532871c8033027429386ac80072ec45d98bad00060bb45d74003975a000c00c84cf0c2a0e7c5d98a3f0e1d00660018c010a7e14e4010839f175a2eac26080190db214ec13c86f700da0e745d98b53147e015c20984c11802185420d8a030c520a7c0c482e906e6260c02588331052098c07683c307aa04e40d8833b03262a5c3208618809718a451f8a030b2a170c06084c70d062a5c38086588033375c6a98deb00063dcc30a80211ea2398c778827d099a389416a82a102a6043c28880690afa2eb46b38565053e0fcc7848efb051e1bec788859d076a12042f981ff013613347318dd70042) (ReplayFast.packedGroup 6 0x59c260805704f21a9c0288deb0e5a06a4288806900b218540ce8f4100d6104c0018bb105de0aa40a6825f003a0c5c1e183fb06160032035cfc1062a2a94554801701ca375c0fc8179090a1b8c1ab84af028615141458145011e17cc03d850280b300645d8802502ce002c26080510db214ec13c80570d4e2ecc5a98099082628fc00182ef0a62031400e83151552005c274803d0b020db416686d707c21972028cbb100160064012827900ae1a9c5d98b53000628fc56a82ab034e172413581b50c2a2dac0298745079601f4494890b012a0372012cbb316a6000c00c800b147e2eac56a86f50556069c2e4826b036a18540298315079601f4494891b124a0294357831d1072138a00ccbb3147e00645bb80ee80332ec439981671aa609f42b28d6702b613841aa8fb317663d447318301099a18a451380251c4a3d0428881a900d200546f58019016a0a7c2428f7300f63bcc3718357004217cc2bb81430a8a0a2c0a2808f0e463f042f78f5502ca01cc199869b04e2096425440199766002c00180151bd6398c6a9827d0aca359c0ad84e1099a3894288806903521ccc0128f4106022ec41aa8fb305de3d442748dd7006a12143718f7305da01ec1ab8ef3004217cc2bb81430a8a0a2c0a2808f0e463f042f784651eaa005c0b2807302fe085c09d871702610056513862916a628fc56a86f5109a12dc05281b70c39004e314800317620bbc59789ff12d618942ae81830e0611f2008c577001f050c2a2828b028a1c8c7b985ee8017002c5d98a3f16ee08244c189810799002e0018bb1002a12845d98a3f16a601fc5d581670576142c007809900b2002c30a8011025a10c4243805108c5002e03f8d531bd61cb400c8e63176613347128e3909ea004c00582ed1de5004e6a9872d031a375c0fc400b802a01fc5d584cd005e01647e08f731e823d446a98deb00161cb40bb801907de398c03480e306021b8c7128e391e0e125c28b80210be607fc0cf85ef1eaa058c33d80131bae07e202cc07f17560054007806b0005014655483fc801f01fc5d58015005e3d047a88d531bd6002c396817700320fbc731806901c60c0437184cd1c4a38e41aa8f0717662ec46b3800f0aca18a45138035092e00840288fc11ee60bb42f98ef303fe145c25781430a8a0a2c0a2868b0bde3d540b180130cf5014600182bb176212840b384bb00e2109416e84450c2a0bf417a822713d60db4241832e805f000c5d884a1176628fc5a98167165e27fc4b5819d046a066430a8b7116d606cc09a863300e200bc192853109aa030c18a8621002100be3198bb10006289c37f85ab0652139425e84a8802b2ecc51f801516ee08244c18981079900765d880030552102c094401580fe2ec47b98fb3005e3d047a88d531bd6002c396817700320fbc731806901c60c0437183571c72133471284f506aa3c1c5d98dd703f2063424b80210be615dc0a185450516051439185ef1eaa058c009867b0a2e0bb47794013803a005400986f8805f2ecc51f8b53165e08d43cf8654804b18a45138329176628fc5a98bb102ce2cbc4b581990b5612a434d807701e500665d98a3f16a62ec403f8bab02ce000c02884a1024e020c00c879b0576142c04c8b77004a089c11a82090c622974533898301ee1a5c09a837b0806130c0d8871f0d81006603f8deb1aa6020c0e1805117562ec40d184cd1bae07e47a08f510602398c0bb872d1c4a144406c86e300d200647e080990a163dcc23a809d024e09c40b38f071766000c1768ef300220a3c30a8539013e1c54030820b0cfe05e412d8515005e145c02c80210181027e5d982ed1de6289c3148a3f16a612c47e084cd1c4a0c047a08f731ea2000c1b18553004217cc0ff819f0bde3d5433d851702f21c5c08e809f0f8e1f0c3d0879f062a08ec2c3812f04d5030633d85f31eaa069204fc50b176628fc5a98003046a18c42138a5d14ce16e44c180f7051a1a5a041cbb3147e020c3cd884116ee08240df861e8107354c6b3807f0aca37ac0b68003176201442508bb3147e0d545a9800b1e0e3d44731806901c606047a083010576142c3718f7305da133477980b50a2e125c01085f303fe00947e084b1095e050c2a2828b028a1a2c2f78f5502c619ec0bf8362804b2eac25d820d004a1094239837503aa04c2028c07f175609c45d98a3f16a62ec40b380830f362ddc31a85b7046a082459489831302207c18984d3018209ac4098367013e20d43e583150e8a152200cc099175609c40d18bb102ce000c15486d30976014410681470a4e0064094860f08aa0e640e682cb01d612aa041cbb1038201fc5d581a31ee63ecc0e18f411ea2398c6a98deb02ee1cb42668e250a22036418086e306ae0264034835502ce3c1c5d9800305da3bcc6eb81f901062eac5d8800305521b4c0288147003204a4078860f08aa073413140839f8212bc0418143003a00542a280e5051619fc0a2802f02d1070e5d88bab04e22ecc51f8b5302ce000c59789ff12d6067411a81990c2a2dc45b587c7064a18cc12884d5062a030c25d83ad03a107065d98a3f03822ddc104898313020f320e0c3011aa6359c2b2816d1f660d540058f070006398c03480e3099a060405a8f410d1e042424b802103da3dcc2f985771ee606047a0856500fe133405a8a270c52359c5d5827106aa)) (q (ReplayFast.packedGroup 6 0x92412e84c70066166c3c08a5514b61cc200cc0111e822ecc1aa8e251aa609f46eb810f09c2000c0078bb11ee6002c5d782ef001a01bc7e0830107e23c247a884dd0032354c13e8dd7021e13847128511176613747318069055628fc5a9800300162ebc1f88f090046154a00cce63004206a42f984950bca0092006c00d176613745d5400d9aa637a40bb82b517560c040058baf001e000c5d883f11e122ecc7a88e631ee62d4c37a84cd1c4a14440d48355147e01a424a84050556375c0fc81790d1e042401a8e390c9e006430a8c8716e22dac0298fc1005e2ecc30a8a3f001e02645d8800b175e000c17784a1056600742ba803f0e1a2fbc054800d14ba298452b859b046a0c94142402f9f660d5c01285f30a0615e43778f410a2e19f44ff8b2f09be1ba477980d10f421664561888d02fa012a00cc4cd1c4a354c01a8e390c9e000c0058f09175e0fc47318de902ee0ad40d484950a2201a45d584051bae07e40bc868f02122ecc1558a3f06aa2d4c7b980111e8215e401085f303fe01347d985851f82006428b802f1de50136007809900062ec47b9830100162ebc1778f510aee00940a18fc10a8a0aa432f819109720b4c308828b009a057421d81450aae0fec39180d107a20582025c33b120100d6001800b1e122ebc1f88e631aa637a40bb82b5099a38940d484950a2201a45d584051bae07e40bc868f02122ec40078bb305560d5437a8f7306023d4413986631f8200d430a8c87003a3ecc1ab80250be6140c2bc86ef1e82145c26f8ef30f421f0c058403580162ebc00786631f8213340018f0907e2398c6a98de902ee0ad471281a9092a14440348bab080a375c0fc81790d1e04245d982ab147e2d4c7b980111e82006428b802f1de50076007809900062ec40058baf05de0072011c28f005e3bca00ec4a1056615d400e401197662d4c1c7400f801e2ecc5bb881f0c4e012c5d9400f8aca359c6a9827d02b613846eb8105176628fc31d80031762002c5d782ef07e23c24731806903e614a4314800f09821b140b380110a16143c266819d1c4a00d47a0868f02123dcc2c283791f82112c2288019002e145c33e85571de6034450185990d7638e40d18361088100465d8800f02ce002c5d784c1000618a418085651ace354c13e815b09c2375c082863b1cc601a40f9852906aa0bbc1f88f0917663d447d984cd006a1a3c08480111e8215e401081ed1ee617cc2bb81430a8a0a2c0a2808f0e463f042f782d31eaa19ec28b867d1de6280c0118615190e110c27483d10b9a0dbc018805513de17a430788cd00e604dc15586428047002c5d780031ace15947318d53099a00d478480111e820fc47a88f73060209f40ad84e11bae04140348579004217cc7d98355176218ec0f985290d1e04240f685770286151414581450e4617bc7aa867b0a2e3bcc501867d1c4a2ecc5a9800f02ce130417786c50c5228fc19a83a506e6008c1a283d106120c0c2ab84430a96034429f853907c21aec0808e39027e0aac01740239766002c5d7800316a6359c2b28e631aa6133401a8f0900223d041f88f511ee60c0413e815b09c2375c08280690af200842f98fb306aa2ec431d81f30a521a3c08481ed0aee050c2a2828b028a1c8c2f78f550cf6145c7798629147e280c19a83a5130619f40478fc105a6003c26082ef0b9a0dbc01885e903260aac039401197662d4c5d8800f02ce002c5d784c100060bbc3628629147e2cbc4ff819d0dd208d4312861516e22dac24981b3095a09b4221838908fa04e44198829011626741ef859114de09ec55482e30ac2005c0a0821b06ed003e0058baf000615946b38d5304fa056c2708dd7020a18ec731806903e614a45d883f11e122eac6f4840502ae1a3c084800f0942133410b85850cfa3f040088bab109a1bd45d98b530c5228fc0018bb100162ebc1778b2f13fe067411a80230c4a18545b88b6b0a3e016409984c70ba21b6c22985a1159e136c3db87ef037a14dc17040119e823dcc00c400f800615946b38d5304fa056c2708dd7020a18ec731806903e6002c2948f09175610146f481570d1e04245d7830106aa0fc47a88bb11f6600447a08579004207b426682170cfa19ec7aa851b0aee003a008cfb3000615946b38d5304fa056c2708dd7020a18ec731806903e6002c2948f09175610146f481570d1e04245d7830106aa0fc45d98f511762179c16382ab0dea213410b80b10cfa192c37780ff00423d5428d81ed002101665d58bb102b2168c26d82888097032c3cd831300961c644c18506805f18a40178bb280a3120c0b7402f9406133c19a83ae804b023c2bb814880330c047a886ef004217cc0ff867b03410056159837a8017002c5d9879b16a62ddc02e898113060f32005cbb100161ccc00a827906622ecc5a980990032000c2878167147e16142b883150806297409a84f8802b354c13e8d670aca056c270800b00062ecc00c87330a1e2ec40b383011cc63d4401784cd1e8238940d4851100d200542c285711bd602d47e08f7305da1144225848500f63bcc00b86e3004217cc0ff819f0bde3d540b283331c4a0c7c0d1873f01a2065c6eb81f0803b0fa41174019976628fc00c8b770412260c4c083cc803300645d98a3f06aa3ecc0018bb100163d446a9827d1cc60c0404c8f7316a613347128153004a) (ReplayFast.packedGroup 6 0x7e413981a31bd637a437a806b02ce13fc07880f500de002c2668e251aa6375c0878629001e19fc0fc8deb00d61bd4253806c80df2ebc2c582ef098204240d880ed098e03543ad84d880db131c086404780160d640488d67099a38946a98dd7021e13d471c800f034609cc33f81f91bd637a4049807b0c52288c01a806f0b820e045d78057176213040058003013a1b2419c806d008e0f24105410d811e002c115831a8213023c005822b1762000c17780a901da0cda083cbb102ce002c1158003071e02543028615175e06e40c44091899a38946a985650121016e5d582710829011602d804503150416083810281fb2ebc78480fc80d71a7403540fd975a3bcc2b740fb81fa03ea046cfc11f660d5404641039e820c0422b40a181422eaa023cbaf05de011a04ac00701290236257808d004900362a9800c804b00940a1404d84f20132029c053176104060b88bae81ff157c5d9406b909a01aa00ec01d1761025604a819881ef0b945d940b5899a02d2079c615087d01be0378bb0807f133401f40238046058a077c511035219ca012c28b004903ae2668e251aa609f40a9406580ca2eca072c7411765004e0098bb2801300245d9409381262eca071c2911765037e18c8bb281bb19645d940d581aa2eca06cc21d1765001e0038bb281af19845d940cd8d2e2eca065c1ef176503061768bb2817b035c5d940bb81ee2eca058c29b176502ae1498bb2814b0b5c5d940a395ee2eca04fc79f1765026e3d08bb2812b25ac5d9408f947e2eca045cb29176502265b88bb2810b2dac5d94083844a2eca039c5fd017a1f5a033c8a10e21011e10185cc80831174005403b976608cc309403580e62eca019c0470082062a00dc1df002f2ebc260849e801f020c0058bb316a22ec4001800f05de10145d584c102ce37f46fd819b007600cc30a87150e2e005c2d786cf114218a451184eb08860e6c25182430a76006c1d983b9077a0eec30d8035060a0fd41a18bbd00620e1c0594035806a1a8c03388550c121a4a033c53b0b7600c41c3401b9766002c4bb840517562ec40b380330c2a003c0f2864d002e000c28784ad0b5e1b3c38b87151446228400d84a50702019408684e6806b02cc21140179766003c01980030276065c00585ff16a22ec41778405175637ec6fe877d0f0625dc5b58b711446005c31482a31362019c454806d0069020e0078aa9154a039400bc017000500d62028bab0a2619340058bb100061c540d888a111521b3c01a813b0062083a007c00b175e287c4548dfb1bfa1df43c18033001e2ecc5a8897716d62dc434a400f97661b3c0058baf143e22a40198b5112ee2dac5b8800f0c12002a007c9b1137a003a019c033080a2eaa004cad3001101fe5d981b316a6017203ecb25176500ce0198bb080f725dc5d94077836602b2039c97704fd019651f845a8067002c0198977176500ce0058a230c5227b44f3806f00662ecc13f8b5107022c9402e8065000e2344149406593f2281c6fe8dfb069e28fc0058b51144618a45d784c100ca01dc5d78a0713f2002c5118629000637ec6fe87830e2a1c5c39587c50d8e01ca03bca3f00162d443268dfd1bf61de403b8031006a2a944508a9f024a0a5203bcbaf0982002c00187150e2e01ce36485b880cb2ebc260800b02ce101413c80570a761bdc2098064802b059c0cf81ab1f821c8c25d80151f6501be005800305fa0bbc2ec85da80672ecc597896b006501965d7840500ca05c42d980e480db2ebc209846080d7288c2d186090d31016627780ba80a71bbc7e083550019013642a852b0d8100be1ae81d080330214017401180220062025c51101b10076307801c807f389436183bf03c500d60058a23072900be044806c8027002c001817b1446143c0094025838a18540e940238cfa0594338867a80433d0433d809a803b00745d84019891605940aa8018803b12e408b40198cce2ec41ab8024802b05ac5d840118916040a007c151015500360aa83570cf6199c012400b9aa609f40018bb100162ebc177800f0826003426083530d8a155c00a8e39075201bc7e08461059a044c18083f11e122ecc7a880991ee61334712815306aa0f746eb810f09ea1b0c0f9852900222ddc287803f1cc63ecc1e8851d051e145c08a86ef032900465d98b5300162ebc007841300062ec4177800d08c206c402b82790d4e01bc51f8a9702ce13041a986c50022006436c801d0a1629742528373083900760058f0900223d040018bb1175e0bbc0078413001a13041a986c50aae005471c8d5304fa1334712815307ba375c08784f50d862ecc5a984610362015c13c86a700de28fc54b8aa501ca00646f581f907ae072c2bc802106023d441d481f30a521b8c7b985f303fe0d547e08fb3004900660018bb100162ebc177800f082600342668bb316a611840d8805704f21a9c0378a3f152e19243aa874900323ecc5308a5702e500565d8800b175e0034260800305de1b14007841306a60d841418bb316a6044c1a4834708c206c402b806f02ce068c35380a3147e2a5c55480150c2a2ddc2ad826d04c217c406f8264802b000c5d8800b175e0bbc0078413001a13042668bb316a611840d8805705061a9c0378a3f152e02640b3809d059a007400a8a5d026a061200ecfb3003214ec36f811f065a08141e1813b019a))) (q (q (ReplayFast.packedGroup 6 0x3c2428880690aca02d47a0857902060e045d58baf009e1a742ef80170d1e359c002800307e20d5433d842b03da007401188550016159c5d88bab02ce2ebc00187c3015a094427483ad08d20204016802b0416006a011ce39004600842bb8025028a1c8c7b983508053003c2b284cd1c4a354c33e8dd70891008e784800f0aca13347128d531bae025a00ece6301d613347128d530e5a03bc0018baf07e23d047b98052802f002c2b38e630012159400980b51ace133471280eb1aa637ac396851100d203bc5d88bab02ce000c5d783f11e12003c511862900f606cc03f81a3035e06b403b85230a1e38e47a08dd706663ecc2bc80230cfa040c21581ed002e00c402780550952007434e808d0bbe025c01040178016159c73180090aca004c05a8f091bd6359c2668d5303462eac5d7800300f601fc199867d0a1e3ecc0d985231e822ec40b38077000a21540d681af02423894075872d0a2201a434780ef07e2097c7b980528027001442a8baf176200245d584c10016159c02b8015002606bc0d68077024214c42c0805f00d9004e73184cd1c4a03ac6a9872d0a2201a47848047175e000c1a2834b0aae14743478bb1175613040b386d904060d1c1a48f7300ae14ec07783f10016288c314807b0052185429f853901ee157401a82151de61bb404383810a2e00340ee8fb300c2040402940058016159c73184cd1c4a03ac6a980090e5a144403480ef17622eac0b38003175e0fc47848a230c521824023822b0d1200541a2834b000a155c349851d04f214ec34786a71ee6005c019801301423d04014800d01ee3ecc779851700a500ce0018baf00122eac314800b0c121a2400a834b068a133411585671762288c002869304f21a9c3e980b7002e3dcc26081670db2080c7318e2501d6354c396851100d23c2402385570a3a1a3c29d8347069203bc1f8807b0052185407b855d006a3bcc37680870702145c0ee800d00c23ecc2e9805280532ebc26084ff09d201b406280c30e0d005e0d981a30fa100165d78009175618a400586090d1200340024015975e2ec40048bab09821732006cbb1175613040b3800b144618a403d84cd0456000c2b881b90a1e18fc228853f0a7203dc2e08213042a076c0f082030452010a002c0270c0a0e040048bab0c522ebc00586090d122ec4260816700f6133404780031f66001401386051e8201f434e869b0d421a7c0048bab0c522ebc00586090d12159c73184cd1c4a03ac6a98deb0e5a144403480ef176213040b3800307e23c2402383550c2a028c07284930886375c0fc818d0d1e00a409986db017a1ddc05087031f820abc77985171ee60032002c5b5002a001401480170d92110c25280450066010c11481e0802b009c302800b0ace398c07584cd1c4a354c0048deb0e5a03bc28880691e82288c03d8075011e08ac213809b064e03f40818f091de60a3c0018fb30d3a2ebc5d88bab07e2003c02383550b8a147428b867b085607b47b980530be618b400a8e3906a2192c06886d107ad00a60138605175e2ec40048bab0982002c511807b0006228436485cd09ce0bfc18283e30a95009e34e869b098e2ebc5d88009175613040058167144601ec047822b0006108430a850f092629dc03380fe80132ebc0058a230c5201ec304808f04562ec4001884d0dea01ac00480370072009c01d8039004e002c45088a700520164037403b89ce167c54f8585159e00ec0058009109a288c314807b0c1201e42d480590d3201bc06b806700c900ee041869f0d42035c11a842100761ee40728467029d020e16c82670d3100e6047800b04562ec437a8baf006e02a45118629007206c401480fb014d00e6047800b04562ec437a8baf006e02a4004862900d62134511807b0c12139c54f85a1159e03ec1ff8237014e1a7c06b8235084200ec3dc80e508ce053a013c00b0ace009c047822b17621bd45d78037015200244268a230c5201ec304800304a600e4047800b04562ec437a8baf006e02a45118629036200a403680a68073139c2cf8a9f0b422b3c03683ff046e029c346869f01ae057c0dd87530076149c210834506960f141b0820701ca0e6c4de80f3007100ee005807b045602c43e9812301ca00ea013c00b0366068c013406f9066147c389849080db03c407a84328053002c450862900d6229c02c8133027a06c4047822b17621bd45d78037015200244268a2300f6182426680030156009c014852103460e0410880e101b6020c09583f903ba01b40048baf0016000c018815f08660d241a3834d040601841ff86b101ad01b62c6869902ba035c1a686b080c303e420c80e9016617c202cc00b144618a426c85a901bd00de005862900d61bd44268a2300f6182411584c709b216a4036800b0ace398c023862900d62a942e2851d1e12133471280eb1aa60184314800b144601ac26384d90b522a944268aa700b21d6c01b88a701bd00de0478003006e0352030c2b50a221b0c34780ef1446131c26c85a9006204ec4268aa700b20df437a8003175e0fc403d808f04560d545d881a301be11bc453865f08263bcc27381191ee63f041348517018e3d04101800d1f66142c2508061057620cc067406d853202fc37880aa808f1334712808f1762002c0018d530122359c02386150c52288c0c7800f1bae043c27a867f1c72) (ReplayFast.packedGroup 5 0x1a445d58deb0e5a1444034857d002e0d7456683110baa375c7d9851d03f215fc008844901a2359c1eb85310b0238e4078805a802f002c511807b000a001c115808f001208d404d809f019a019c031837d0d222eac02488a9012a139c1f180ab08fe18a412b854b01b227e45d8800106e215d42108089010a1854065848d009a2a8c27185cf0dee1ed4192810b069e11e2009c00b1152023c11580cb01922a5a006c00b0ace2ec400182ef0bd6059c5d7800700f6182c4fc8483014a021430a82f5045602e425d8071067a173c0e8822706da004c09b854b07020af41bf80cc8013002c00280070c5201ec047800d002e0034005822b00f618a40028095144622a427383e3001201740448567015a022c03e83810c122ec400182a90e66059c25d84f309261534236858109e2004c00a81750c5a0b0442a80730a5602f434982370a6a035c1a781110295005e34880cb091a2eac52c86f3002e0e340714017801608ac03d8629144622a4004805d0112022c03e808f1762032c02682eb091a2a8419484170b4a1cac1988951043100565d88167001600c400f84fb04a1004e5d880030c1e0db435a400d801608ac03d8629000a288c004805d0112159c0568bb106ba2b545668bab01ae375c0b384eb06223ecc00680e7087211b42c0866509522154111400d899a38940758d531bd61cb42888047175607e401f80c11de6002c2b38e63031a15fc0fb82a10afa2ec40b38f730c5201ec04a8a231152139c1f18009015a0e047a0800f0aca023c115835500063f0403180110892359c13c80990a62031407881750dee00f42d9812906da0e9c02883968013002c003809b013e028c0694005800a21545d78bb100122eac260800b0ace059c1158003002e006c00a8043040604ec006838f13fe185412a810710660062006c00b0ace2ebc004801b001a3ecc7318f091bd6001442a80131ace159405a802901d613347128d530e5a03bc28880690d1e000c1f886ef020a2ec42dd8015175613040b3800f1e8219ec21581ed003a185427484431bae11b41868217011a192c010401d975e000c00288550012002c2b38bb11756059c260801b0086005410184cd010e00347d98e631c4a03ac6a98deb0e5a14440348f090aca004c05a868f1446359c014862900f600d42e08381003a097c1fd82ff0725006e0058a230ace398c5d78f09001237ac00280131ace159405a802910a62ec45d581670c5201ec047822b000600c4254802701ae006c7d985850372298c53480ad0aba1f0432b865b02361cc200dc6290026002c51180310952009c30285671cc603ac2668e251aa600246f5872d01de)) (q (ReplayFast.packedGroup 3 0xd5405a85cf0a2e032c05d802f000a10c47d9801100a60d8c266817e800b002c0018bb105de2ebc00382f5044e0db409b854b057a0332000c00b0ace288c314807b011e08ac5d88003000a0254454800709ce0f8c00482350842026c04f80ab0c2a0334024800108fe019c12b854b06e215d40078555088e128439984bb09e60cf4236860f0b020054278832902ea03fc42a8532801f0014005822b011e002411a809b013e01244548a23012a01ec27383e3000e02ac23f84cd0c52095c2a580d913f2159c5d8800106e215d47b98e2501d607dc73180af1de60a842108089010a18547a0800f0aca011c1aa8d531f82) (q (ReplayFast.packedGroup 2 0x2ebc2f5856b0a1a3bcc454816709ce0f8c006800504f214c412780f11066004c5518aa105ee138c39584170d32131c268877d047e061c2464005811e002c0018bb105de2ebc00680631f823c1c2b38e63099a38940758d531bd61cb42888069051e012c2f581671e8201ec30589f90906029404286151ee6) (ReplayFast.packedGroup 1 0xb0c1215945d8800300f618a4511856700020bf4052860b05de0bd417980dd00821854042808913f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000802000a00000000004000004a000000820100010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000802000a00000000004000004a000000820100010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000802000a00000000004000004a000000820100010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 44, 53, 59, 85, 87, 90, 114, 157, 159, 173, 183, 219, 229, 231, 234] 0x4a00800000000802000a00000000004000004a000000820100010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
