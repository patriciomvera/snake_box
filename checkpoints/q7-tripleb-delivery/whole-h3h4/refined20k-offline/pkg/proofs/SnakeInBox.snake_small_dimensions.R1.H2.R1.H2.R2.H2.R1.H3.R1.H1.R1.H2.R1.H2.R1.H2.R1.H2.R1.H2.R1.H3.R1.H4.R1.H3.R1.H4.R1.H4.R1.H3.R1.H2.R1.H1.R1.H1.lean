import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1da3345686d)) (.fork (leaf 0x15629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13225c4a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d454839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43b869) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11a804)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3346588d)) (.fork (leaf 0xf21a432829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1ea3946a8c5)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c436831) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1131ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x72064)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e27c4781f) (leaf 0x126645274))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbcd722e2)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xea1541a815)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635469893)) (.fork (leaf 0xf21d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x17e2ec578ab)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de37c6788f)) (.fork (leaf 0xde1ac2782f) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45588b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x116a2b)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x20238460881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xb7d68236)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746689d)) (.fork (leaf 0x11518f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x1822c4578ad) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ea3cc728e3)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1111e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1181ed)) (.fork (leaf 0x15a2a4528a3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2b44688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc53837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de39c578a7)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d22e454889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5983b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be35c69897)) (.fork (leaf 0x102a03) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10a163) (leaf 0xb5d64234)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3446688d)) (.fork (leaf 0xde1b435863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746a89d)) (.fork (leaf 0x10d18f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61d439833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239464869)) (.fork (leaf 0x1822844f89d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11d88a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219c32829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4888f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee15c1b817)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10c16f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c871) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be27c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb9d6c236)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1622a453889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16224447889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45b839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea35462855)) (.fork (leaf 0xee19c2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc54831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744d88d) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45282d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x18620c21803)) (.fork (leaf 0x1722d44a835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394668ad)) (.fork (leaf 0x14227448821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc2d7e23c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10e1ed)) (.fork (leaf 0x1c62ac51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5689d) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be3446788f)) (.fork (leaf 0xda1942682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1e634c59873)) (.fork (leaf 0x1722c454889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x107607262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1722d44c839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e434839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c456891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a899) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1141d3)) (.fork (leaf 0xf21dc39837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de39c678c7)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622b45582d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023e440879)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1f23646b899)) (.fork (leaf 0x18628c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x79072)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4e899) (leaf 0x13b846))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbdd742e6)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea39452865)) (.fork (leaf 0x13e2744d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762b45588b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023846f8a1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3783f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x85)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb8d6a236)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12223c46889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1dc33857) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb0d5a2b2)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a859)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1722d452835) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e891) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11e80c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc53837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc2a835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5382f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1622bc568ab)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6588f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021f43685d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e478881)) (.fork (leaf 0x1e22c456831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4b88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb6d66234)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da374668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11218f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1941a825)) (.fork (leaf 0x1822e45b899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a859)) (.fork (leaf 0x15226444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14227c4e821) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xbfd782ee)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21c434865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4778e9)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x128820))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1ab) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5702e)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a473869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125643484))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbbd702de)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1da1b435865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22a453889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6789f)) (.fork (leaf 0x14224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45a899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e22c457891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c63867)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb2d5e2ba)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3a472865)) (.fork (leaf 0x111197) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15626c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2d452895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e821) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f2fc)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0xee1bc33827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x15629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2444688b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e638c69873)) (.fork (leaf 0x1d22a452889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45a899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e43a869) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622b454831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4561234)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0x121812))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x10f1d3)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x109147) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1d439863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1161ab) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec5589b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7506a)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xbd5732e4)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2744680d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432835) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4781f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11718f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc54839) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544a855)) (.fork (leaf 0xee1cc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc56891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee3cc738e3)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622b45282d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d2394718c5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646a899)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11620c05803)) (.fork (leaf 0x1722d452895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744c821) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xc157b2f4)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744888d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ee39c5b8a7)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x16625449883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be35c69857)) (.fork (leaf 0x104a07) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f478881)) (.fork (leaf 0x1622b448831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb6565234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xde1b43584b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746689d)) (.fork (leaf 0x11018f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x13783e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c23646a899)) (.fork (leaf 0x19224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844f89d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xbf57723a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x114a27)) (.fork (leaf 0x1ca2b452825) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c69893)) (.fork (leaf 0xea1942a835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e29c4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x12622c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5602c)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xba56d236)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1722a453889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a224447889) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c457891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de39c53867)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb255d2b8)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0x15623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12222408809)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e821) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f23c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0xde19c23827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x10f1ed)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19a2744688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239462865)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2dc578a7)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc78881)) (.fork (leaf 0x1822c456831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x139842))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb5563234)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc548a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0d416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc33857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c718c7)) (.fork (leaf 0x1762744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c668cb)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0x13224444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc59833) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4e891) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11d80a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32849) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d432835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x109145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x13e2744d88b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023846e8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2844f81f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb956b236)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc4c839) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc33837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc56831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb155b2b4)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2c45682d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0x15623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e891) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11e88c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce19c23827) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x112a23)) (.fork (leaf 0x17e2c45782f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17a2ec568ab)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021f42e83d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be2844f897) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11b806)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x11318f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b839) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235462855)) (.fork (leaf 0xee1cc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10f1fb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x16e27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da3345688d)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec59893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1101e9)) (.fork (leaf 0x1822844e899) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xc05792f0)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a432849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1171a5) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d432835) (leaf 0x1288a0))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1da394668c5)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1121ab) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1cc32863)) (.fork (leaf 0x1762cc4d83b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5d03a)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbc5712e0)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b875) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc48831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce31c53867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb355f2bc)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x114197) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3746d85b)) (.fork (leaf 0x19626c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14e29451883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xc3d802fe)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d241f2424384860a52203c857174e2152200c23315bd0ffe1e3830c845f08bc56f43fd913e1bac2cf855487f71b94540871287eb227414443e9924616942e043db95c20f7c1f38091082e0a321ecca830e250f5e5338a4887ab2b7431786a087a70d441a6828c87a3285450b8187830e2b721e7c0091546284453c8ac4879b2b9452c8a7107910f2e42c8ba510b90f265728a4f175a292a1e3c96b12da0a221dec86710c20a521dbcadf03a208ba1d6c3a908f50bde17b82f9050d0eae317896d0c0d0bce07e80ff05190ba617a82f3050d0b9e17482e7050d0e8e7ba8f8485930b246e943a1859237421cfc2c91b9d0e761648dcc87330b246e542ab855633aa1cbc2ab19d10e561558ce6871f0aac67243898556338a156c2ad19b90e1e1568cda870b0ab466c4383855a335a1c0c2ad19a90abe1578cbe86fb0abc65e4369855e32ea1b1c2af19710d7e1578cb686ab002c6574339859a316a19bc2cd18b10cce1668c5686630b3462a432f856e30e2160c2c118510cb61608c2685870b0c60d42d185863062159cc0b05a20acc5fe432185a22fe218bcad50c390c4656c8526861b29fc3f889c086132b743558b730d510bfe177828685fb0a6c2b0888d0aa90b7e6f287f31bcd0b266e380011b910af639087230e4a1c9c14a887b10fa2bc215dc90307020dc20c2c18515b900a6077802901e90ad6032805e856330c40388c32855f32cc14e8cb4855b334431a8cd28557337c1508ce0816f169c05b8ade81c7327c64e8b2318e903860708c888017002c64c8c8902a2002c16582cd1932038c6258c5b18da002c16682b71932038c64d8c81190631d46348c5905be31220a8cc5f16423182071cc8918822c5c621400b85fa038c1668c5d0596313c1648c3f058230bc0a882ad055e0ac415a82ab00163e0c7c08bbe8017002c5e642ab85562f6a15ac2bb17c90ac615a8bf2855f0ac460142ad855a304a0a8c2bd1841038e16682cb056e0b041618c7118e6317c6308c5b189631346208c3b1852306c07182b3055e2fec5fe8bf717d605445f440e39816038c60242fd859a0b2c15b8c85190e31d416e8c6d18b6313416fcc3918622c3c61942dd98ea317c58e8c6085a30b445f3829717d10b461578bea859b314414f8c5285970adc1648c3c856f0b2c16682b705660abc6068c0f180e2fec5fe8bf717d6053c5f442cd85863072165c2c118550b2616482c3057a307a164c2c118590b0e60a8003182d0b06611829b18490af615682b718210ab615882ad18010ac615a82b117e10ad615d82b517c50aee15d82bd1f023dfc5de42bd80162f2a15dc2ab17b10ade15682b317fd0ab615882ad17dd0ac615a82b117c10ad615a82b71efe3df45dd42b780162f2215ac2ab17ad0ace15682af17d90ab615882ad17bd0ac615882b31efa3dec5dc42b380162f1a158c2ab17a90abe1568bdd055e0ac47bc8f7717690ac60058bc2855f0aac5e842ad855a0abc7bd8f79176d0abe0058bc4855b2f4c155cad7179d002e5698bc0801300245b4800a855300245b3800a854f00245b2800a854b00245b1800a854700245ad800a800f00245a2800a800b001458080068543001457f8006853f001457e80068007001457d80068003000457c8002853b000457b80028537000457a8002852f00045798002852b2b6456a8aec851b2b5c5698aea85132b5456c8ae8850f2b4c56b8ae6850b002c56880088507002c56780088503002c564800884ff2afc005427d952e002a13dca95001509ce548800a84e32894005426b9446002a12fca210015096e50e800a849b256c005424592aa002a121c807000d08d64028006842f2004003420f8ff6001a103c7f7000d08163fa800684071ee400541ff8f6e002a0fec649000d07c6323800683df191400341ed8c86001a0f5c641000d079e31e800683cb18ec00341e18c72001a0edc60500050766301800283af164400341d58b1e001a0d4c58b000d069e2c480068347161c003419f8b0a001a0c7c583000d059e2c0800682cb153c00141638a82001a0b0c53b000d057e29c800682b314dc00341578a6a001a0aac4fb0005054e27b800282a313d4001414f89e6000a0a6c00709de00120a5c00709da00120a4c00709d600120a3c00709d200120a0c00709ce0012098c00309ca000208fc00309c6000208bc00309c2000208ac00309be0002089c00309ba0002088c00309b60002076c4d5001103ae261800881d3130400440e7897e0022072c45f0011036622e800881a7116c00440c987420022063c2b1000903161578004817b0ab400240b185520012052c2850001025e1418008812b0564002409382ae0012048c1530009023e0a78004811b0534002408b82960012044c1490009021e0a3800480f7045400040778226000203ac1110001017604b800480b7024c00240598122001202bc08f0009014e046800480a3022c002404f81120012026c0870009012e02e800080930164000404780a60012021c051000900ee027800480670134002402b80960012014c0490009009e0238004804b00ac0004023804e0002010c0250001007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1f9c29d455b8002205c3f687c88aab0a6c2ad855480bf0a6c031805e8c430ddc1974539853614e226ecae5090e1372284c29b0a3913ee57084190a1112a62ce84fa89170a6c24543fd85360ff2004c00909510eae14e83aa8c3b0d0c5a683448a8702b414d807f05b606f42a1461b868e2c541a0416d8b862ddc2e4416b95b605ac593816c89a7134c07b440d881a2b8204cc29f013111de23b8ae488e311c4572447988f22b92003c0070f7918663538adc8c2f1aa456e44d180021f22153c2a715350aa615484d08c2b1dc456f46138eda2b7a1e7c945079d050e31a8ad70285151e001854687bf0f7c5704611853a04621d2c2a30749183e14d805e8313062456e43e787ce2b821eec3dd15c10f8e1f18ae087c30f8457043e587ca2b820adc2a102b505c60b88ada8c1b05ac56d405580060152305c16d15b505be0b78ada886310c45714607853a181a304c2a9156d18165258ae48c07293c5724601948e2b922ffc77315bd178e5288ae48b37293457244d794922b92239c47315c908de11b8ade86d30a6c2aa43338eea2b7a161c76b15bd054600484d6806f00dc56d40a386d2028c65380e3193a327c65485ed1912323463c82c318be02dc63040a38b360ccc64481510b36028c1618c7b18c60cc42a582b1065a0b442c1832117ea2c145fb415198ea31e40a882c28147317c0518c608baf06cc2eac265047113de74184f71d09173656f876d17221dc20b4c16915b516f65728a810dca0bfa2ddc0b3015e0a1a2dbc7810ad2171209bcadd026e06440c645af84de010407745ad87660a1a2d5c00909ad16a62188ae28b07160c604433386663242233c4671e91169e2338f468b370ccc64942b1856230d22a5c54b188916563518adc85ab38d416a8e368b270a6c17185428b2335bc3948d708b1f3a0c46d8e848b1b35bc3978d708b171afc0d68589852a161e002828c8b0b36b41368daa8a7f35f46b78b411ae1140671a88691c6d12de04280810e250b961fa82e506e10d561de853f05290cee05a82388317062c56e433794be2964578432f85ae0dc216ecb4f06e109de570829109360f7a136c26d04ee1ea456e426d84da2b7a166cadf048e08c2165c1d303a20a1a15bc4b715c90abe56e86330a090ab614b8500825f04bc56d42ab867639ba07cc62b0e461c5a070c0f3162a03e206ec34f06962bba005c5850b0e0aac15682c1199e0abc19b832f00160adc16582cd195e32746588c5f05ba03746308c9f0b6e30ca06ecc39189a038462f8c9d01ba3102070cc5b189231646378c8101c23252197c32f18d20d540718c7c866f0d5407183371902325c0058cb08b0f33b467b45859a1233ea1becced19e90b061be85850666325c1608337190516166568333192232246558c9f164a3272199c2c118fe31f416e82c385663192160c2b3065e31aa159c3330b0a161c16082c30b060aca2c3c2b1186d16162a58c468b0730140228c068b0336e40038dba8aff37cc0028df48afb2044700457b9d720e6c75b456795c23c6421e8f1a88cf119c57045539eca0aa47b343399eda00247b74337865e31bc19c854b0596312a197c3370aa60ac419745538a9631222a8c6330f3e1c6a2a7cadd032a00fc0c342239ade088c6b8454d95ca10e41fa8a468a9731040428c428a93327464f85f90be60a5201cc51315a600e22a2c6330f3e0fea2a1c06700bd150614f828c8a7f1f6441d453d8e4a1c8c1de453b93ca272a20ecefd083a3bfa29cc8910abe155229bc5950b2e0a2217fcae5148e2ea452742eb85d60bfa29ac04d00a207da298c05d00b207da23ac47515c914be2f382948a5b06d40db82868a4f094c56d452595b6049c0c8816e8a3b06dc02f40458a4a011456e451795c210ec1d883de8a2b0f141e18286886b10d421f8aee8a23121c1d7847a8427084c146450f8be22bc2285c8f111ee0a5221ec43d15c51426094840c8a0b1a8456e450395c62d4c21844ff926a251457844658966119227ec5fb0bfa2bc227dc55f0b810fd644f83f489f32b7c3d086e50ee113de47388e3052913d63e98ae109360c8a279cb2f031113c639a8af089df1f9c24784ed93b2277c57844eb882a291a274cd271a7908566b782151ae1139e4a3891889cb15bc38c44df8c62137a271c55707f908c61188ade8847108c57744e1950218ac389871b0ae607f426fca81078e13564e28ba513910a9643a84d484873cb41528f2e8347068c12144dd875e11e226dce8306a63a1226ccefd1dfe27944f3829489ab17ac4ae44d3962603ca267ca4b17362942207c633081d133672c8e6a89933b0c1518ec489833d3c26044c784ce03ca262c3af08e5130e56f85a515521dc2230c4611eb113062308f56897f29e45388af0896f11e459d847084672b7c1198b39045d0a4e1498ae089532a9453c87ab158912963f38217091f270c5d989c6891716542aa4481891a06e423a444195161102194c32716920ca2234cefd08363bfa233cf43093a3d12232c1b908f5118e4198ba7106111867a982a71ea9117e31989c088bb1eb4229445b8dde1bb41444455878e291a229ca81088318cc38944159136105221cc6eb0dd20a22214c59f0b81105e20d840c882b2264144418d831a2b72209c6eb078d1046431886515e1103e5408a150e261bac37483c705121fb44e0440d87c6)) (q (ReplayFast.packedGroup 6 0xa34352803102e11e1656e8629139207c430b4783810603ba3bfc37d072d1d0e56e82af0c661d0a3bdcd210d7e348a3bacd471a9d07be56e86270e3607bc30b4773825a07d23b8c48908f51dbe6b787371ae1142e741850b1d091db609683e483cb1c640f287128ed71f3c2684761838e07241434757837606f4143475390b22e8c42d47518a322162247c1e503fa123a3a4cd210d72348a3a3cdd50526375a3a1c15f0c2d1c4633e86930cfe3a8c340839f0e211cfe042833c8e6b1c8439a46d78e461b5a39ec60705111cee13380ee8e6b1c9c57847319cf63a42397cadf04ce08ba395c3bd052a1f9442f47118d0a3b5c3868ee51dea3c121b0c36105191c362c1857b08c2193c1be84c1072d1c2639282948e0b20d45ce88368dfb1c942b887188def15741b446f58c4e1c8c38d46f383fa079c38d46e98a1a179c2e346e195c610ec28146df95ca06fc36ec48d08e5127e24f8ae0815302d413280ee814f029c05482868db3285c2288854839f073c0e686988daf18ac38d427384e62bc224ec487093905c656d860d165205c2368c28f069a0caa34bc3bd0e621a5a240cae509661202366c1c503861a62365cadd142a0aba364c5070559149e293823f0c291b1e32c86570511098e13182388a130bbc05385088d8b048430846c38aca17942e246c1852a0ef43f3885e8adf15bc39286b78e3a2e2c38c44bd896612f430046b5833606841e946b3837a06ec34c44f395ba13cc0c3449d893a135a2d6c3b10b591ac635486a500d60ca2357c12902dd12062408ae48d5b073c0e682868d572b9424481c308e51aa60c8819507a5096612382590c2904ee09d86108d4f2b6c222812d02d11a960c8819505191a8e03783228d43121c23d45098102018c284449d893a2b8234fc253047e13e234cc2c5058e0a1a34bc4110e560ef2349c4db1d211a3e76f8eee873b3b4c757839c8cab3a2474d464d865a39e2325ce5f1cf1192672f8e728c8f38ec72842df85be3892322ce111c4916067088e2a8afb16042be46439aea362a320cd751b2118fe30f8d5e8c7b352c6af463b9a9635922c5c58b1a790d7e1af8d188b0b33fc68c457f86be344a1ccccff1a250e0e1c1864d1d390e0e1c1864b1d150e0e19686491ce90cb619686471cc10cb619686451ca50cb619685851c790cb616f857f1c4d0b7e16f832d07060e646ee42df85be384a196c63b065a190c6d1463b8c7219046c646398c6e18fc6bb46378c3e18f46b0461f8c3e18ec6a6461f8b1618e469f458b871218dc694438986be0e2468a42b58536004c17382b486bf0e041af8d00854b24ac15182a48acf1ae40d5858a89bf045c08984de89c70a6c2b584e28aa71ec430f45338f6214ca295ca8f12e1132e55889ee88cf2ac42954279955a28120a2c279028906c626581b085670acc32a42d185663234168856719490e0615983810aa6323a121c24308cd194612186508b07160c328468d9df63c2a344cef91e151a1e77d8f088d0b3be478446839db23baa340ced91dd119fe75383a08cfb3a0474b467b9cfe3a5a33cce811d2919de73f8e948ceb396473646739c62391a338ce331c8d19be7198e488cdb0e5470e42c99b2e0b22335cd99059119a66b68d808ccf35ac6c046659ada360a331cd451aad002e0058d348cc3002c6994655991a0e02159c6550566319a32acc6318f50ce67ae8338872f3d6c19c43879eba3d821becf5b1ec1028e0518d1c8643028c68d400b8146002c68f42c18642340a051c65506fa0e5c1c380a30582333232ac3211a0d194e1908d0486733d7c19c44619ea21182233cf4108cd194679f84668b4f3cf42d3464f9e76169a121cf170485160e78a82428af73c442c1454b9e1e152a1d0ceb507410e7e759839e89933ac4264857b1d7913262648ec88c9b3a1c325ce710c933974323ce4f0c8b38e42c2ce230aff0b7c70743959bc60e521c7cde1071d0e166ef83848afb376c1c142df873215f42bf8dd905be37a22bfc57f1bed15f62be8e02859336a416443639b4e0d8a198cda5066116066d0832c8733190c1cc85811b3e16146d745818b0236f2321cd890c8335cc31fcd5d0c7b352431dcd3b0c73349431bcd1107130d7c67e438199460b421afc5670c6e0e241c08cc519420d7a31bcced19dd159e645855398c631da158cbf705610e8e5fa82b086730e8c19c85531ed50ce619c8f7287470e8c2b385531ed1159e19c8f708487090c79585671e41090e1218f348b07160c79485671e3d160e1218f328a97152c79385671e39152e1218f3087430e842bd8ec087431324766439f873e15ec75f439f89923b2a1cec39d0af63aea1cec4c91d8d0e561ca839d05be37c21cec57f1bfd0e562be8e0a871f0e3c1ca82df1bdd0e562bf8dfc871f15f47044385870a0e3c16f8dec871f15fc6fd43858afa381a1c1c383070a0b7c6f543858afe37e21c1c57d1c090b2616483830b0a36da1c1c5811b890d8e1d083630b0a36d21b1c5811b850cc61cf83310b0a36ca198c5811b810cb61ce832d0b0a36c2196c5811b7d0c861908395014633241c2432199da33ca168c2d1071e0e0c1b18cc685a333b467842b18662152c158832d05a20c842c143b5876a2b82312cf23142e3c92102c3bd052a20e4102885a8a3b0a6c03e851c82330a7409d81188c4708fc09681fa8a77) (q (ReplayFast.packedGroup 6 0x1a3a459cefd1dfe279c45948cf800a0a52411caa9104523361788600918f127c2438602918b020c1c8833c918717bc2fa84d8873f36741298d9a81470e7c05188c11a2d028e0518d2e918334846918d0f166a343245ace4d05e2392a459cefd0b563bfa2cfc5a10d910bf62cf82fc903f08fc05a85d6827f06d41df813e856b01bc12781f5166e07ca04ec09d05691fde0cb819315dd1fd62af836880530e4401447ad95be08fc3ab82308e8f2a3425789c08d072a0436a86d70e121c6a340cadd0a461a02131c1b304c5090656f8241015608c2340cadd0f5a0aba334c5650bca171a0d2cadf016a1ed20cec19d034a0f4a332cadf04622c7c11b447795ca122423b43a38cd219946b78d711ace2d046ad43a1923a222c48c41a78b86069c2e0427f837e08e2139c27f04e50e761d0839c870b0e84340433186620e121cfc0a31a610e763fa8682872b1fd47734383873e3a2475042b1873a1d1c15883a307050e3e1c78747072a387a3e7c38f1c3513261c78e18873f13243fb40bb9d4a0e7a05cc0b90175094e1298ada8d47126c35146af8d5e2b6a3b5c80b0ed513d63e784f48da70ae457142b5801a0ad22d5c427103d156636985590ad60da2134c44f04d216aa2c2c6530b0915863698560915f29fc2f148ad81ee2c7c07848ab816a0dc2454ca670b35229e1de88a58a1a20e2451c1f3025a2b6a450cea3073d22662918504817702ec14348418f620a52245c55f09151ce636a88408ac3158439c489781ea2c2407b467f8cfe1a02449c3890b1613a43c38d0c911b3a34444c7f71d3e1322441cc9f020e327202dc05300b521fe71a8b551c6d195632a839c80b7016c0fb447795ca11cc5ac847690fb2b7c3cb877d0c2917fe56f82c316fe17fa43dc6d30aee1bda02bc1f500ae07ea43ccd5b0b22358c6bc487181721a62436c031032a05ca109c049050d0846108821290d70b84246847a8c332b743148a150b2a2e4430c43d98aee1bac1ec4739912e15dc1b4458d9ade35c42c6873915e11e6e21b879a8a7f35fc29f8d5b1ac5215e3c7876f0529108e0568850883b3bf477f841d08451d066b787411ae1214e56d82470c19214603f860e813b026c04e8286903f109414689e5103d213e3fa8ee4909b2d1c193484b8b6a16cc1444849851e20c2423c0ef163603c2420ca8314a520f63f9861a90630cac5868324905f272c5c489c4905b048456d48258f0215a42e048238dca2a04529435780060d5c1464821810a020c2a2481f80060a52268c7ef09a1207656e81891612062a40dc121102f093c0fa4813824a0f7a404ca150619201e136871a900b011c019860a81e7020c078404f81e6013c077480395021802297c0fd00f203d20d5cd211a4606ac0d6828c8207179429741018202040c5774801823a04d430844c595ca121c26247ff80b6014c0f9402f805e05a222acae5150211523cec4890f391ff605a80b706651f36495893115e11f2e149832109a11e5656f85a515521732312cae10c4a1e52388c6250f961f347228e571c7e1c42160c3a31a1e2b7456d8cfb0f0e0b0468b8d2a8e1b1894386467f8f9619fa1cec7cd0f960e722a5c6250a9513263e584c88ca70e8c329457d8e8e15f21c2c747070918e61d182b10c7236421c7c747071d19b63a3866c8ff70e8c160435f85620e8c1af40a38746028a196c2b10e8e0e8c1968e7285bf0ac41d1874705bd18fe1d182b10c7d18de1d182b10c6d15fe15883a30afd1fe615883a30c72362a2c5c3a30562162a1c4c3a305620e221c0c3a305620e02071c3a30562038a30fc3a30562187c6b246638016198a326c3a30e8e0ac432645838c4a160a121c6250485194631286508af718942bd46838f9a1a0a340c7cd0d010e7e3e5839e87431f2c75483a08fef1f3476a47f58f9a3b5a3f5c59d0b420a22304c9310c1104fe09f8610807705a401d816e8e8b0a441bb82d706451d063a2874105291fa656d824702d11dae3f6876a8fcb223c44882888fc7113409e81848d4f2b6c01a824f0d4d1f8616b83d306511f7e6b782211ae11f7657286e515061802197c37b065d1f6e54086330e351f5e1bd83288fab327c2f68c9c89cb396c26d84e48fa720643e4c93f12311e4624d879085ab0b547148e0d1c291f1e3128ef70f261a34328857b08c2193c26087c88cc31c545c987128643202c407828880170e8c33083211a1a1f443e3800a86430c8400547d18f0e33e23e6cae31d9e0ed476843a3998204bc66142b18562144c1d147cb9d5a24cc75547c99ec60ce23e3c2c1014500b656d802d08761f1609681688c4f2b7431386b90c2d1abe0c886ae8f131e24368828c8f870a641a6861a8f831f2c3f184d08f631ec44e446e98bce143437487bf96ea170a2f5c5e90bd62bc23dec0710ad20ca23ccc62b0f3227223ddc8391076144c3d981688f7315cc24547b78fe227323dacadf0467099c11947b3887a2b823d8c20f13811ebe251847d08f51eae049828c8e2339547348e7b0e211ea654086d68f4f15e438f479d896211ea3cdc43315dd1e660fe871a8f2b3bdc346870d0f273c1478384691dda3bc23c8c06f0ee51e3e6b787331ae11e3624a82a889cb398c73b8e8c85a30ef429e84e485670ef442f40e38566038c168478980d60d4419447879a42066469143599d060d64742417195b6) (ReplayFast.packedGroup 6 0xf9c59483e084af110c241825686ff099c11c425786fe095c15448938fb2218441c4707993a043608688928e071c2438387030f6128365bc80f888e32a345408470934714044d1447195ca0bb4238416382c605642ca45419dfa3bfc26c8427084a1502502c3bd125923a647484c0841f1f9c10789ca94032b940e58470908f020c137884693ff10941f349fd8e223b8476e490587222412188c0450621277e11e82388dcf31d467d89df09d2001437349fb9dea02ec42745ab93ce16aa4e8ccfb15b62b74687878713a10b3656f80ab059927e671489d493ef09744fac757047127ce570812d0886125c1ef49f188b208546bc49bf872226fa386ce210a021c32382cae5095e1c12107c235041d27be6c9836293d71b3c3c0861493d334ac4bc49df98ea33ec56d84e90f8e1d242a449db8eae26024ebc5671a45275671f897c8aab15ac2aa49d382e20bcc4cc49d1873213a2419c1c3038a0a1a01ac037006a20ca4e7ce631ced26fe03f833c86ab24bc1aa49bd83ae22fa4ddc99d1dfd0b761c885bb05b926ce4508e8d136507e62dd885083ef07dc59381f8937313a46a849b78d4a06324dac39d1367222442949b189d218f24d7c391016a0b724d6c62b1353279c26a40e58b4e1302069c0d301ca05ba4d2c983000a215a4d1ce6f1ace03a46c983630992358c6bc86711c5a363c721833104963854266870d9c521c3222ccd5108b1256e0028548805f00bc56d44599ab621e46b1895a828b051422c49a19b1e0cc2449c10f15dd21063c088928f0b1e14420499f815e01fc0774987847e06fc4c3499d884a109c146423395be02d41194355877a0d524cdce651cee136c746499980f2225a0e6c1cd0275265e31589e71385265613682c281db03b4080481395c21224409495f92be2b824c9c37f055126463228646931f22d4570498d824a18424c5c62d0c0d250e4a18ae08e5f2b7c05a872e93131b8c3fac5770fe9261e133833a9253094c11f83328eff090c2d3877e8a17070c4c043579d063a141ac83570a151ee62af87b88d732b7435c8618841f083c49449858d721afc14a413f824204fa4c1cd6f129a35c24c0c1210c211c1617682b68dbb2b9417086dc86ab1c1428683548c4f189c0b748b5825a22d24bfc5c70a2605a24bac97505291fa609187e892a727744f18af08b47168c28385c09253216c5b8885e8d93147c364491b93ca0a523bfc46109821dfa469ceed1de2234a327c64f098122d624f83de912715a44bb81688dcf1b9c494485392a6214a3e3c6e71236224a158c8b512361b9c158462592a61892388c9530f8d1c3645a89530e2119d64a9870c8c8f22d4323463992361b9c31c44cd916a19d21cfc8b509990d7e48d835e865b22d448d86e7073e0cb216fc91b0dce0b7a31fc91b0dce18fa31bc91b0dce18da2bfc91b0afd1fe648d86e70ff1162e48d86e70b150e2648d838881c7246c07144e98dce13a230fc6e71236187a331c6e70cc5002e373800b1a8a3562326c8b50dce246c1cf864c88c3254c23044c192a613024bec8b51ca925ee3738d4292f31b9c6a0424b916a395a0c9c24b032605ba4bbc92f0a2617024bac7e70d822dc442d49738c6227024b8c5f90a1a151a23ecae508fa128c23c49698fd621ea4b3c7f1139525965728479167e11ca384c7230e11258e091861092c302dc05a861492bf04b424483de81d70f7c07583e28087010c01983a492bb08546ad495b9af6351c31e421b84362bba4acc63d0c8319041984135818e0254146411b826a046c308495795ca222c4544955895e1b94572487f90fe38824a9cf4b151a3d3235acd690a7d08ae136822b0c29067635a819d01b912762438ae5093e12745d9859a92a317145b685c8929b088410e828c8277048c09d46e79a6e34e40e0c1c10dce2b7a281c3b50a0511d657282e1098911c6572847508e1250e1f38b2d07c5250608580f0808f011c14648ff925e23fa498c7e7126124ee2598770926f213c77a46438c8615f2498c52110b524b63f3885a868f0d1458c83469253246c56d81ab1106224a493cadf04ca02d41174925875e12243b649218252182a08cc12502310e061c0891b98be02dc6304917899238b248ac487075e131459f84788edb2b8421d876c920f0dec482c0a106e11dc61d782ed0ee111d65af84748fab0ebc23b43818702038c3ea8c8892032b8c1d786e091ff141c41c48fd8abe0a2247dcadf047e2b7c0df823091f300dc01a883887fb02141fe48f78a4223da1edcae1051a0a3c1ed48f78b461b2247ac35100f21872479cadf0f021732478c7f310b523be56f86db0b9923b61988d791b1d0cfe19e8b57067d23ae1e987c3068601e414648e99dc2169c7788f010a95239609183de80b30c8c02c832a86630e7c19842b1873e0ac22bec39f0af90d8e1cf83628cd70e7c33542c9873e0b2216fc39f05bd238e044808702dd214e1ca86251dc23b720d6c031035a214a242c485055112ee25784bb0c05098e11f826291c32a0431887b091bf2b9453388850c090f5e572888b07ad1dd6096823f0eae019c0fa441995ca2aa444a860085eb071417a807f00bd04ae570812b08320f92074cd7d0a7e16443ba40e781d2039c1f248dd891212bc17681bf08f5236e21e83df076b0ed457148739c6a21cc71b48d787e23bb2469cf031dba)))) (q (q (ReplayFast.packedGroup 6 0xf7a35cc62b0d71249e28685c292232b945548956859b0b1c16640d38466034a487ce4304951896321859108411606706858114d626cc4cd8e7b111219f43498ee10cfe228442786248e7f108431f85910c851c3670685011c2a390c125870c8d6739bc70686b30b02282433d42b795b610ec15b46b39c1a160453589b3133639ec3498926856f2b6c11f873e855f38846ad8e0d1345034e57180d315b60abc3728ae515c210ec1d7895e855f034c0e08adb15be08fc33240d395b62b8c570843b01a60abc4488ae5075e257a157cadb056e2b7450c86b30f3e243c57082af15ca2b8c21d83af12bd0abe1578add13e614841e3490f95c62b74359865901a6195c3f28ae515b62b8421d83af12bd1b861d786e09003244448782c28e931c4c400871a8d672b6c3598ae2845f1d243bd8a04815b2b7c0e980ad045d29ae7108501132127ce5408add0c66114c3ed87431003067c35c46b395be08fc359473f825a05ba359cadf0d66199217dc76f0fbe19aa15bc80101a61cfc17d84af056e2d84571480181a61cfc56e89f30f3e2914448888f147e1b1c2ff880101a51cfe0698ae5110a27cc37282f115ba1e7c1c8873e90032b8c442842b100129a6497850708c527ce5718adb058a0b1c53249c985d621424a1c391065d1f1657182c5058e276c34c47b18dca1812076c24f0f8903ae16b837b072202841b840d395c62954075894301a6285c56e863315ca2a043cf86e50aa20fec0cf8adb15c210ec535892f01da1ae456d8ae1025a10ec1da849b07bd1ae64e487b10de60a52076cadd0f3e18cc28681630e861d8c3a585c281d72b8c56d8adf058a02d416387ac81a72b8c15f80a115c629545728a690dca2a0456e85510f3e18cc1fd819f010a10bc56d8ae314aa2b943728ae1025a093c069843b1502285c56e88b513e603ac4088605072225ac35c80450a4603bc07680f694d72b943728ae1150216f42cd83b5116929a65718adf01562b841628adb15be091c01687ac94cb2b7c11f87570cc91cfe2048453080a1cfa400c54307222b6c11f82d716c20b1416386990eae048440089810076100c4754a63991219b24a1cae316c22b6c570843b07e2250a42bc8570006260a4c9c07f0c390e1e24b899286730e1c19c4a6180f203da1bfc2cb06fd0b3616282cc90470f1c4114a5b95be1e042d28a2694ab2b6c57083af0876257a35fc6bf0b2928ee1de8a3a8e830e1473b86850e81292636786f90d6d1b16433875302ae20e21e1cadb14921b12166cadf05960b3205cc3c5078602e2435c1b910d51c1e3838c9e8b3f14842cf4a518fe61fc44624a05877a25d205ccadf017223ea35ccadd0f3e18cc56d86cb0b2a1b1c14d8699024205bc35c8a05130907e616281f90d31293e4a387a10ade2932273c5b109cd29361de86c10a320f2a525ce8d01752926090817502dd0dfe04f837e948f266c05d41df83be0774420478f8f1e1522520c7cf1c5928ee28d885a85d30f1428a82e910a1259e4b38adc94670ef4395851b0ea51cf6363873c8e3b2dec38e466d9ab6351c6868cfb18ea0e041cc866d15b9236664f84fd193922fe2b288d9117d119624682d908c91b9e5468a330e8d19b6373863d0cd928ce3f98713010a0d12518cadf11f62c7c11b49678d8e0a24290879f055d1c0636787090e010e5e53f896686fb0df41cb4a2d95be1b6c3c087948c5318a44e14a2795be1b3c3cf8332944b385443cc8791341288e4978507104919b6321878f0fbe19b464f8c9d0a92042c002898286ff091c1bf49fb81c60e624bece2d10e7390c4bd433b85960cea3a0c6751d1a27ec782464593aa25f443986450e82190a50ec0bb07391a3e7718ef11e0e15ec1218387067203942a58f011e0611a476d868e941326cc73d49eb9a8e353c31d89f093af39f474849898b7616ba3bac375074916062c0850113a910866a386370c86257421046c98b3a262210dcd6f1ae2088c10d466d99f62b6c32184210ede19ae4eb8d20802b00540068774813b004c00a809c8b2f203c2cb86c8871f19ac1c742c985920e3a266c66b0cd91186164866c870f11841c3437d88c20df2125c24b099926ce1258e6892f7092c73340a3814625ea1b1cd9506c525e66968978922b27ac56f47f5910e1fd20c9c19315b523de48a8ae4902b205447b493b837224ea0d6c1ad15b523761d488dc92df0afc57147cb823e04c43e54925876a25ba1dcca1d15bd07361dc81cc845702dc11542f5924a2b8204dc09b05e91f8e3f18adc862f04bc18b413580ba04d202ac03101fe065401f8054932b19e433f86e292a706542a046e39cc639f4748864b136515de1708906815303bc054899488831b8c2bb879f08811fe64a98efe8afb122423945338a6628222a9c55314111476033851c88431fe42be441f8842107c14649bb93763bf231cc9dd1dfd15d63cf86cf0eed143e77e8eff13c63bfc26c88c313ba143a198c639066108de56f823f037e08da245c575091507c60f889c28ee712243b94a2189d218ea4dace911365072e0e58ade924f22844da477f8af6152c3bf44c18af613020e5c1cb124d287e0b78b030c150b06160897892fb39044be4a1d8b321e844f54a1b85e6225a4d7c2ed135d284e3cf85fe941f16446bc45a7993e042c64e44c18486152c23085a7070e130419c448395c2) (ReplayFast.packedGroup 6 0x7cc6ad8d8500a2358c4f78d790992268471685b312962dc4386854709b1012e64f800715ba00d456d8ae315522b844b7850108762a247108cfb0ff6028c3c38d0f1a2e27a46aa8a671a8e353c6b4853f025a28bc79b8a2b14ae3a647868aa5153e002c1d18c75125e0e044e889eb06c60e3c339804b125e166445e85c48097322419887cf1c5a390c12580c71c1a38540588169047e361421086b312722bc4505839704be22e4408883a8043012c56d8ae315c210ec1628a8914ce04b452b849f154a2a7c3b4823f02d20a140178977125e144c03885c303ea17ac27e8757045208b401080e080973614369839115b62b745718ae108760b14544896f0f0e33ec3fd8d0f1a2e27a45338d471a9e04b424f8f0d040626844f589d1070231d405080ed049e095401680d501ae00c40b781f506e2065c296804b1ab616b44ae8d630eda03146bc42038a02388467d87fb01462b6c56e87871a1e345c4f48d5514ce351c6a78d690a7e002c1d18e0d099a19cc4f784c91c5a390c1258ae114ae3a6470a82031dfa3bfc0d089e713ca24bc2a482210fe23bfc77e89e7175222c446a88b9125e20442b888a709b1088635988bd050631d42108c890bd616642e242038a0238847068cfb0ff6028c56d8add0f0e343c68b89e91aaa299c6a38d4f1ad214fc4f784c91c5a390c70a8e2913aa26cc00583a3099a19cc1258eed1dba2b845d48a571d321c342c787f10cf219fc34286751e0a3bd442788a11d2239f47328a6b1162235456d843b0406088463a428595b62b8c15b823f08760b1401680ab0eae205c11c806302ee2332141cadb0876088607680c1065d080e3f88adb15ba1e1c6878cfb0d9215e46448421193e327427e88651416080c318830c84070c8442f402f925e2ea420f8ae115c62b6c21d82c514ce04b424f8769047e05a42898977095201c445b81f50eae0a5c017828908c6097c26f41ff8a5a1d5c15740c785722b8a003cadd006a0e6c56d8ae315522b8421d82c514ce28bc79b8edd14ae2e6c5528a9f000e24bc1108add15c600d40038ba9083e0b1452b8b9b154a2a7c2898add125e0a0c1cd80b1040607fc2f484fd117a170405b87eb112e0a74063422182d60a141418ae3040607fc2f484fd019a0ecc08c85a90d6e05e40bb8220850b132c1428599117a1712142cc9f15b62b74571896f0a02388467d87fb01461e1c6878d1713d235546a38d4f1ad214fc00583a318ea0e044e889eb06c60e3c339812d087605a411f8d8513421f3c7168e4304960a1414182c51d323c3464484211c2e38a44ea89b30b761a6416f81b700fa164a16fcd5b0b1a0b7c3238e651cfa19f433f82b91c4238a44ea89b305be191c7328e7d1c1a1acc326858f1369132e4978ae315c22ea421d841f053a0ecc3f5898f0da620442e2829311fe23f2110c08501e103362dd8897018f021435b84d300fa010414340b18a2624bc45e85be800f0e6c56d8ae315522b8421d82c514ce04b4514849f17361a9c076824f005a00c4292816f03320aec024828d00ae01a429681f304421e5c00385cf0e310126533824f07362b8421d812d093e02f405880c7116a0ecc2d680a700c607d4025804906e20d14066894b112d0aee570802d15b6093c21d812d07ca0f741d985ad0526029c03181f500960aec40887ba806b0e6c56d8ae315c210ec1628a8914ce04b45148a2b14ae127c5528a9f174e21844328411108620fc4e0865103ce0ef414f803515b6065401d860b049e24bc2b285ef0a2616fa01ac99d07ca27b41ee83b309960a4c5038a03152603b4127802d014e00d42d682bb00c6012c0fa4a93853e2b6c49785650bde16fc289816b15230a3c35244a9925e12a2547c7970e5a1c6a467c5ad119d1cb6396869695132b8c1d3844d0861173e1cd80850b9e02840828896950f38345354651945628a44e5456d8ca2193c1be43698ada0da2173c00d05ce2a16033860e835706ac56d45dd810a17740774a7d8f02126c03688a384a6228a401cae50dca200a047c087011e207253dcadb04a604b40b44a798dca180220ccae514fe106253bc34307362152076c0ed15b500b656d824f0059248656d83d30d5224824aecae3089e23362d685a88f1b110c3c6487785c22332320c43b15c50a9e19b82a689d3222c1c8837086630e043298d1713d20e6427489eb1a8e18dc198895d0c8110de5338822870f1cd443b82bc84ab10dc12a8386902f04b440b433b84ce0cea0a8c27502a129d64c1864294e720cc2be43d795ca1b6c55483d6929b2b9436d8a67044504660da8118919f0a1c296811891532b9436d88a8812302440f945b38142225a2b0c5b30ac10a9e1538af08eeb0234049881c8ed71f444f447158e2a2e5c38b44d1878e134231cc1c3027a26320d0c6391df9066e0cd81a10519107e4b5876a8447166c5d984d684371e042d28612826b35e41b141018e66233c4a640c59ade088c4c1821b026a040406287748217327c64e810b083d29c607183b91911107e441841f0e0d29be4e58b8b138d29b6363859e92fb13244be42198432056a527c267133d288e28685e70b851c36737870c943316845114a0982160a324d1c0850d6d0e2e3cb871a855f361415743759c5a1c3212bc257014e2bbc1ba838b06e1266e40686cf149d10be5718ae1085e2b6c21d812d0936)) (q (ReplayFast.packedGroup 6 0x7d640683a083d32b6c21d87e883cf081c11a89c483bf0e1c43a82bc83ab213419240e99a9e35a40744199803a005c03c83d30685065e12981c1044e184a04cc35100f203f404c418f95b610ec09686a5009105c621d86ae81f70e043298d1713d2354430f8a0f066103b63638a1281af1a344dd8f050af615b206ac2c515c5031e2dd851c800f001c57040b187221a641b2807f112d00b617884e9058a16ea010c8671149001e0038adb15ba2b8c21d8a8900423cdc1d78a3d146a1b4c51f85a91022107c52a80b115522b8c56d843b12de2a2451e8a35147e0ebc2d4802d14a902c60638add00423cdc5718adb08762aa41d785a9089e1124162812d0092064c0ba80b0818f04b418f80d514aa0a4c49780c7075e2b6c21d80d7053a157c14488ff0d9a260417a83bd0c6a26a206bc9770c1605d428540d585da1b340fc40d18f42033635c8294818f15944de85c4805b02dc50b82c7083e0c7c3f5829d0d320bdc01689c90c6211b44e087f3137d00b64978293117e00b41cd831506e102c617683af0d9a26043d782568043008476e407d831e1ada034c2d712090086554802107220284197404b8a12233a01ac0fd133100860108cfb0ff6028c56d8add0f0e343c68b89e91aaa31d41c089d11aa235a429f80351cde2b8c554896f0a0210ec5448eed1c420b1474c8f0d00160e8c02580b70b321da46c283910da627bc706838f099219cc71680690a0238843fd80a31a2e27a46aa8d690a7e002c1d189ef071e19cc70684c91c5a390c1258c89125e31d477e8eff09b227944f385ab0a1a15243ef80790c3e35e444b89a1020e38542df85810ad21082034c70d1342116404185af0a5a164c467404b99f61fec0518adb15ba1e1c6878d1713d2355463a838113a235446b4853f125e00d45718aa912de140421d8a891dda388474c8f0d154a2a7c00583a30096051c0a4850d1446152441285c3191227ac19885f70bea0d8c3e7838f1c5a19c436980c50e19012e010803509b202c467d87fb01462b6c56e87871a1e345c4f48d5518ea0e044e88d511ad214fc497812d1cde2b8c554896f0a0210ec5448eed058a3a64786800b07460e4402586d300d227ac22c884103be16dc0f4826f010617b407d804100f903163fc8efc816333ec3fd80a315b62b743c38d0f1a2e27a46aa8c75070227446a88d690a7e04b47378ae3155225bc280843b15123bb41628e991e1a002c1d1839100961b4c03489eb08b221040ef81e9010616bc03ec8cf05de183a034ce0d0a02388456d8363071e19cc2648e2d0e1a26846c2823f0bae00ec4208d5b1a8e26944ac404b9c422aa474c8f0d15c602d405780b31b0a233c36989ef08b238341c789a1099219cc1ba402199f61fec0518adb15ba1e1c6878d1713d2355463a838113a235446b4853f125e04b401a8ae3155225bc280843b15123bb47108e991e1a002c1d1814b028205342b285490096052c0a6854902821fec0518d1713d235546a88d690a7e2a247768aa912de388457182c51e1a002c1d180b70b321da46448d850c3e27bc4f8838f134219cc3e78e2d1c86092c010826f07223a6404185af0052233c2a0801305de0b74386402192de3a647868d5b0ede18fc3218e1700421aca025c5c512ee1b0c0ea81690c1632246b8823f032a187c6bc8d850a820d8c4d0838f0f9e19cc71682b90e1900d656d8ae30876001c5cd888514fe00bc01a812d125e22fc149849b07bd00d601a8aa9072202841974049943e2b6a01bc0cf01a205a201acae315b610ec56e8b9b000e22145448a7f005e16a450b896f102200845528a9f125e00d44a5803715b62b74571896f153e2a945cd8007006a252c1cd892f087622145448a7f005e16a450b88110042107c3f882c512da1fac3fa83c70a0e170c024884511fe0a4c21740498ea60ab443283bd0eaa123c31589c30e36278408c84fd019900de302830d072e29540f38293077a0d54362875311fe097c1888533140500d65718adb08762b744428a8914fe00bc2d48a1712de204420f87f10db200b401a851f12da122c144403595b604b456e8ae308762a2453f896f0fe20b142038045005a0ed42d48811058e1124227885f077a064c31589c313ce27841f28411092e124c5478aef119e01f4137838d015e03ba017c3b5075e1812016c7f1061a0e5c0f388110565008615c8ae2800f2b745548aa5153e28bc5158a291e6e008456d8add15c62aa4570896f0a0210ec5448eed1c420b1467d87fb01461e1c6878d1713d235545338d471a9e35a429f812d145e3cdc76e8a2b14ae127c74c8f0d154a2a7c00583a3006a001c01b824515e2282c0178a0b07363bb467d87fb01462b6c56e87871a1e345c4f48d5514ce351c6a78d690a7e2b8421d812d145e3cdc76e8a2b093e3a6400583a30d4e03b4127802d1c1a0aec0188525099a01244ee898302e23bfc1cb81ff00ad00be63a892f070227444f58363071e19cc0178d8513421f3c71681a10da61c341cb825f13ba0f741498811107500de56e803507362b6c5718aa915c225bc280843b15123bb471082c519f61fec05187871a1e345c4f48d5514ce351c6a78d690a7e04b45178f371dba127c74c8f0d00160e8c02586a701da093c0168e0d057600c401b852502de133402481990ce6260c0b8829f00ae1ffc034852d0eae) (q (ReplayFast.packedGroup 6 0x40c322415d92aa12ea09ec13d03160574308457d8a3215f213dc27b15c919163c085f482c3058442f4571852a1c242b8871e83cb1e842bc81e48c731e843d3435d9d060d747424185825a00ea01fcadd07a6061401f844f033a0632314c89915b9187e4b587ed0f95180e24f8489044517d62b189508bdb285c21845eb807e25022f4c4870759177624382d9096611ea2ebc2d70da117561e3827a8b9f25dc0b4405780ae08422e2c289064212c22dacae1090e26742da840d02520a322dacae1051e27fa1bac4870f1101ae03583748a4b38a44ea85251c6d16ce53889d08b5f0e9c2d445ab95b623e441d87b302d10eb625783ac89ef1c6c0cf8712896b0b84350409393ce18a2023c093008d129e2b786d705a225d2216c99b0f421b5a20bca8b0fe2270a200c2cb08f50d8627b800306c10efe136879f080109ce54686330cc1046e37e83bc80e7046c2ab8add0ebe1da42d0859d142a01cc20b8a7f078e09cc2d0859d02361da43af8073058a0b1c20b83c714fe21dc1dd82cb15c210ec28884050b5109ce1398289040e18bc09783bf0f6d105e57283bb05b21b7a1dfcae108760e9c20b40738aae0b1416b82c7077e01cc570411b8aae046c16282d7058e0efc0398ae0877f16742d087650eb60e4456e8a150ebe02dc1e3882113e6133c3198504823716ac05b82d7058a0b1c1c885a506e20dcc1df842d094e0b1c162811b0a861a62253c8eb096a129c11d8434877f16bc1df85430d3116be2d584310b5e0b1c162811b0a861a622d7c39105ae0f4c475861d080601fc3e2411b8eae046a2d5c54315c210ec34c8123047e00ea039cae505961312030c06100e6183a2cfc03f01c1163e11f89f48b1b10ec544458b8892113c5774581871a0dcc1b8457d90ce0f2a2b6c5090862285c4e0455b850e16b44b14557847e02dc1338239037a06ec34c4173832204a40b9453f90ce1d4217bce631cfa19f433f868505ee19d2299c2d7070d09ee53f827b172a1802292c9d50c8a21bc71a452189b63a3228bc5210a4a145c1194525902a2b72290c521127e2b8c40c87f102aa0afc42a45218a2e2b7c50a8add016a1ed228bc895155216d449187d2859f144c16788388a17230c062427f847e09fa284cae3089a0eec21844ff8526257a27acadd0a4628541ea4009942200220fac94703e913ce57283bb0e0913ae2ae89508013253c0044217842e20ea274c7f30fe20d1a273c0b707220dc226bc24f0f21134e56d812903220122268c7c715b511be2be8ae4813b0f1434c846f01390b4e1cd82d3080d133e022852304ca03ba265c0a30ff633ea21ecae1087a280a103c113040d08ee11d89f68873044c21c41b983721e721d5c3bb075503ee2c580fa81db03b456f44c194e62b920a3c147147512fe08f84d085cf10ec570428185021cb20e2c1c505cd12f63c088a28437086c56f43c1878218e2258c6590b3d12a61628ae2892f0ae457144938d1e07fa22bca1708ad123e57286031756135a240c4cf15c90abe32b82ae813301ac04c417182e22b6a22dc71d0e35107e13685dc82330ecc08c41018e6e04021f1c88f083d0e8644386c886c30d84741427b915e2b92139c11502622b9453f84ea802f006c00b81aa815302a45714255913e1bda0fdc5c504a625fa054c2c7058a14b416382c501522b740fd8013119e2b820fdc36f0d3202042c940a995b60dbc0548ae3058e0b143b0823f0ba902a61b6848115be2044054896b12da07ec44f8a6d07e907ee2478adf015225ac12a8ae3058e0b140fd421187ca0e840b741fb95be2aa42e6825315c22ecc1da852d1276166c37d849f15c22b6c21d812d0eda263c0fd80bd0076084212ac6ef092d02a657182c706ce0db4054889d0ab613d412a8ada81532b7c054889f0d8e125c3cf880081532b7c40880a90dde29b422d40a995be2b8c15f881115520ae449184e70106123c48c8945126a0dac1b6836f0b9a12f424984a915b61df43c58253142a20b409f827b10b61eec05486910526271c4e0827315c227741d9843b07c512a634c829b01d90956570843b00ce04b42d68254892f2044536845a84f7219420884bf105e09ec52944938fe61fc4462448f8b4a2b7a12ac89d022a047c09887ed04aa1f2c27a8b1107bd111620884ff079502a6022852108b602a2014c083005109de570812d04ed0da62ab836884ef111413b44398872262a245cae50872115222cca7915c9088e1118ae488432b9441986dc84072b8424d8ae10516080a1e7c37906e61fda1e4c829077a209c0d343ab896221aa1b0ce8506b20d821d0c03b0f550e5e3b085d4842f2db441b41e783ce085c41d4185831600ac0c2438780da0dd61a8832686832b9454087b086632b941768a0086471cd436786b685ef3c1477a884f11420bbe26d8e9085bf05b42e485c300e224cc19142dd95be166447942bd8e7e1e3c32142bb8fe61fc41a042b395ca1b5454083c8855f1bb41d540fb81f62682156ce8f11110a1656e828d0d4a022c40e428391d20ce212bcadd089a1f0c2a7813995ba1a941468139103909561e3828907ea156a125cae1087608d64728ae081fb03f4530409d80fe0272113cadf0ef21e5c30a42218f460f3a0d8c1890c6a13cc3d08660835f06c40d742078c5e1cf2101cae1025a145a0ffceed1dc63bc44698f070981) (ReplayFast.packedGroup 6 0x27ea2c3c1eb1a2e25e467d89fa844b198c1124237897e13441d1815d046d0d7e0f5835e8b0b39144bd45379c8a26ca27fce43136513d63e78e2e8993132433743639af60d8a273cd7b1341132e2658d548017132c00540a38146354a268c0a31aa912fe051800a896f134431d44b189a218f224bc4d11aa10e061c0858488d70e0432940e381c616121a3c3470c3507560ea86c888c7175457244398d2e2b7a215c5a509cd081e0988206866b25b419a43f98e262b8a1e1c5af15c50ede3708ae286131a3c56f42e785b217a2139c7d515c906e62598272828f0ea40dc41418282051a171c0af05c50b4e44886ea827304e456e42c9942e0b4a160c80f0961072e40687c88227132c16081131b0a0b244f785b3039509fe44d887a844b0e8c112423793de0b22112c6a7059107ae0718652839735546a886b482bb356c2c8867c8227002c6aa83a281a310543ee40b98b5a2b82056c8210812101419e409d813a2b7456d80b915c6223c4488a3f148a02b416280d0815b2b7c05680b5076e1a62068c5c5053a16ec13f80ec813b0274571888b15b6044c23580b901a228fc5d48a4302ba004c24b892f08da28dc40882c5058e072c570843b0e2604b42178293044a0e440ba817903d508960b7860b04a6144c0158463079226b417a41eb933e156a0e5c39101420cba089cae30d9a2b8c3b88ae081a32b7c056872f03a21a6205ccae301722b7c1368a45147e034400982c281a31b3451f8a4504da02e456f8891111e1b1c56e8adb05ce004c30a825301a20f141e140d185e200b418d81f881732b6c05a88fb1122099c447822511160bc41c880b506e224cc13289af102209b451b8a43148a2b7436385c50c5a10e427b871b061204bc0f58355077a1ecc3dd816f0fb2261204ec1130fca02e456d8a3714862914448888f15c60fe439b80d1013a093c36683c301361a62068cae30a12072c0098ae10da60ebc0e28811041e24bc2838669127613fc36f80d083970afc5714113947e291451b8adb0172072c3d0863109ee2b8c089801301a60b9c28484e10d3e2b8457186d3025a0ebc408892f077a13fc3dd41cb95c624ec57040d395ba195c56e87a509e902e65718adf15b602e414e887111f5033650684a681732b8c2158adb03961f9451b8a43148a223c15f83f9017203341368236819b17b440882b9059a083c49785070a6e19a421880d305261b7c066442b95be237457043f98c822b820fecae30f5e07f21eac6370c490b8e171851c869b285c22683fe866b18bc40442758f2e1f320afcadd07aa18bc30b815f0f0908d605e83e4838b285c38941a980de12340e1881a82cf12dc02f401380262b8a024cadb15c2048c11a8a91009104ce1bc8370811f220c2d385870a9100fe0b381a90e31004e05b8013053a1a6403f81c4802700fc3f58ae105b202dc2d085a509ce023c31a8109002610ec56d401395c20ebc099801300fe0712099c8130d310426408839105b20a4c18984bf021204ca0cec43b15b5042603f810910a104ce57083af0d321b344c6408f95c2121c1d787ed05b216742d083c7150204cc2f6808e8267270436683ac821311b41a1408f88762b6a01fcae1090e0ebc3f587ed07f2169416c84e706e60de405b83910b3a16841e3859915020d3c1a6835106020c14215846d095a0cd40fc819d112e023c01f82750e8e1e6c50a810902662072215c2d915c21b34288413382660a3213acae10bda1d52047cae1142e1134215858b13960f9c084899c807f18cc31a881d007e09d40ce403f8c6a18cc047803e87f3169416c84e7016e20441c882bf0b3a16841e386e515022b74410879f0c6628543b087eb0fda27043a383bb07f22b74319859d0b420f1c50a8a81016e20843b087eb0fda27041dd8747058e0b1416c86ad0d422b821fcc54503de23441a1833d06060c0456d83f909051d8614e81c50d311d7e1a6884883fb162c3cd843083df2b7450a855109ee12640f781fd0d8e1fb44e6475b87220cba3aac9cd1382106c1f3475180061a0a1e1c3c30b511d3e3a780068e6f2b7450a896680d30dec03445b1817a0f7a278c4f115b907d62d88aa903e9047608e8133078a184225fc131082a12fa396ce6f09c91c7617683ac8e2710ec2d445219cb6192c290416182c22152386c6cf0f4215ba382c29b0d3116be22685ae8df7123423dc3bb08f51bb63e686e88dd71bac3dc46df925e008236cc3e70903127c24384808d930c9c1928933052620e2361c2670b1d12661de83cb142a146c360438b85020e2c20840c7858a031c34c42a9893209441bc82a88273007c00e8019089a04e235cc3c5130110de2d2882487c3222c21b43d795ca0f5c5d98910861f0c3c18583de811f1dd404783e08d671efc2e346af872203d2167c43b059d036e037803181fe00c406d461b868a186c0428a8d0e251a9e07489ee8d2f08fc118425d84ba277a306c44708962bba167c3af09fd00ae14982ce804f009c015860c8ce31df43c58af08cdf19bc338887f1c591a06546855089e32854340439987020e62140c86510c60a0427886968d230b1416388328d1f169448a460f9a2e27a2034c0a900d10196032860e8cfb359c6be46758b4e269202ece210a0227e2028c05100ba0d0a328ca2305291936099818c8c8f247c25dc5690b9504f609e8adc8317))))) (q (q (q (ReplayFast.packedGroup 6 0x14843718e7d05de287205cc7810d3a02241f0807b15ca001c72d804d15b625bc2808e211c1a1d746c28d0f191207ac68b863709961e1c67d89fb13721ad44f7891710e60e4416b890700160e8c2308673073e0114136899f01723bb479b87591e1a3a640708783009e061c43c88b31dba0322082c2d70219032670a843681732b8c3f1869880f72b841f08e0d0d3a343c0058c8903d6345c31b84cb074602243ae8d8508c22b6c3c38cfb13f626e435a89ef09920114136804d0722267c57182fd05da1d647868e99075e01ec21d80d5076e0fe405980a10b7638841b28a1718ea07340918501122e356c43c890f1c2a38a44ea84ff01721e0400384c08173396c26d84871cc619e43688e7d05de22841ce80f9020a03c405c8079150e0a3437180031e722a0451e87030191041640285d481f3064432640c9810a01e42c287148173322464e80f10e7e01e40d5408995c2032479b8ae5008a1a7402683e10172343c0058c8903d6345c31b84cb0746383456d878719f627ec4dc86b5099a2b8c1368391133e3c3474c878108760f0c04480b50166361430985ad13de05541fc84510a0203e426d810505ae2b8c56d8391133e02cc2d683f9089210ec4ae80a10f0203cc09b869906ca048c08641059ab616446b1810504fe10640ec834c821b20141e985d50f7a124424a810d12a103e657282f70469022656d843b15ca01341c8869d04da1e0402280e10f06013c20f8a8105ae0cbc1b8893300d603e40c683d10c6a1c5c38187090a7a00142528839029e144c1e3808914120832064c04501722b8457182ed15b601141368391133e1a743c08699053a01ec05a80a106ca184c0aa865b0cba119c188800302b214340b685c900e21ef43f086a90c9901ee56d804d008a09b41c8899f15c61a6409183af07f2113c21d869d05da1e040708371006e24cc064806b026601ec1e780f908f901ee56d812315c60ebc21d818d02de01ec04bc09703f902e61368391133e02dc070804f15c22b6c2ce85a115c610ec1e182c70d3202e414e8123038a1fac40287ed08ee0bb400986aa88ef2b941e38a6f0cdd10de71489d502ad073e0e785dc88332b9413d827f078d0f8615c8ae285ef22444a64235878e16f20abce5b05ed013656d87a10099027e2578256809b2b8404f8ae315522b94026826d008a0ebc21d8391133e0dbc34c80e1009e048c0ab851314aa182c352848704690bf657187e30cc5065e21d8ae5075e13ac052895e813f1e8402683d715c61694026891f02621a742b4809f0622119c32e8391008a2b84136899f0b4a0ebc21d836f0d32038420f829d0246055c17e851307c2196c0b4819708ed027e3c081550a0e027c10d4157923e16943c08419086d04c60ac81570261013616b804c81f309b4027878301c2107c3528005150203e414a81878be61912082ce6f1cb63834264839f0cee388448b88731cf63a44450839d0c5e222439689d51c52385447680b51b09032e44f8a8107ea0f1c4b9404d86ce0132035c159124d014e0ab85c8809b013424d8ae0809b16943c0804d00a61a943688ae080a72b8c065851315c210ec0b5404d86a20c9c038826d008a01ac026805312a217441c880f0813f248c2d2826d008a0fa42e585d1020a027c07040cb95c61e0406581870d520c9c24d8ae0830f1e04065869d04da01140c38ae108760ca41a7834b025a05bc0c982510b15032e49185a504da011403883e90b9602fc06585d101c1161631a89b6839722540e544eb8b5e2b92269c5870cd112ee17f809d14a5123631e8ade8833041432343db918613642fb80c485ab21cc16a8584842b085447643c1876a10621bac82101dd04ae09583da82c31fb40b0432b865620c4192807112661e042e042e595b610ec269420d8f0213aa104c15d1a8e03a2098c78109750496104820d01dd042656d843b09a60dd2056c391143500061638ae1000210ec56d400195c20ebc0568001090e042430f83df024a20cc143807f0b25042600082c70c362b840ce83af0bda25ac54087ed138218d4570819d075e0f04098811507220b9418081088783257c56d40ad950202b400085bb15c20ebc4b587ed024a0f040e186110c6a27040e28ada8397248c0e5445f85021ada200c7a312290eae32481ef8e7e2a1a056c2e115ba100456f845f07762a0431986e50f3e0eac56e8adb12d628543f689cd1016050408a811f026213dc0f786f3052a0e6c3e08ae1082a10ec05685a88803117c1dd800105da12bc163848d0801117e22f8adc8d0310ec4af445f8fda25ac50a80959502117a044c089010e182a048c095012111e656d843b007511ce4b2847308f20704340435b8fee0f3c1ad83268d470e0467d45879a1a161a350c8730b0a1a5e43f8e288d1f12c4321418595b608fc0c24239847e08e2040c08105b62a12337c99d081912ce2fc854686632b9425983308cd333ec24b46638d322b8a2cfc69915c503fe07f859e8ca72b6c21d8a7a80671a94146803302d5024e4e1809312350e061c089e912f223041cc463d802623ba2f4ca2111da139c10a85e88c770dec351463793d21f44071462f872a27f4570427b882a09ea079c26f01e5189616b87888c370b6425788330df517a66ad89b08bab0b5c3f086d100a60a322d9cd63026916be419827281c7038c4f489791182) (ReplayFast.packedGroup 6 0x148c1698007046900de011804f15ca0e4402586cf0016299c571892f026215a43c0804500fa053402987250e02028435b8adb025e021421d803701ed01f6025804f15ca2a04367800b0f52008c571892f02621e0414a819d10221b4c449851302d602fc1da807d0b7902fe218815502f6001c3bb40a785ee08d203ec065000d013e570804f004624bc5b8804b0e1a002c3678ae3026225bc1d78adb01aa071440882c70d821ea4275404f95c22b8c1d7800b0d9e008c4978781008a2b6c1fc82c701aa01f41d782ed009e0dfc19d82cb0b6e08f412487af021e162a03ec61506661a5400384ea809f099c05a80e08097008c005878100962b8c49d8ae080972b9436d804b0a462b6c003804f0c29012e0118ae50db6002c3c08045079e25843fe804a809f02d4131404b8d2a001a011c04b0b4a3c3457182bf0016008c57286db0b4216741e380450b3202dc1e78a8100ca343c56d80731b0a1e1c1c8832f18ea0b5c21583771d3232242808f3709b63b7467d804e80cb1a6c50a851b0e91013e72d8e211c1a07ac1c084d102ba27bc48b88730b2212fc6ad866708c219cc1cf89fb05fa053a025cae1019e0dec56d804f0a46008c57280090a322dc43c0800b15c61b6c16b804512de10ec06a80a700ca2b8c06a82c7009501963d4870d15020a541de80050fce204416386b1094e0b541e881c500fa06c41da85ad0e36271404281a300ca1c841528229032213b2053c2d7018602fc06080a70fae05cc091886d07a5033e57087810016013c06785d30bb629244a840cf95c60b5c035c119018d013e3c0800b15c6008c57286db05ae01141c8804f058e241c05084c3058a293c2638287019e07a4570404f826e32240f58cfb01c613440ae8adb0f0e008c57286db0016356c0c48e210f02140426d8e5b18ea013c05a87fd1b0a130c34a823713de3a64687867313f60e7c4dc8879148221cc05a8d850f0e3c3479b86d31c1a38540a78edc809f002c09b805315b6008c57286db0f520e443c08ae305ae03e40228923098601ac133873b052a013c042800503ba0fea07cc3710c4224cc035829502aa2b8421d8391008a1ddc1998aa904ce293c39d84c706e2013c34c88211266048c07c806b100a16220aac81115020e44571804502aa1a54188852908ce09e432e865b053a076c0ec84df11c21a6412d81e7149e10f40c8ca9f0c2904de1c887810016008c57286db008a085c3fe869515b62b84079c26f026e0e4410b80b3015e03cc4238ae3087603542d685a912ba16ec1b28449024604120c4c2bf15c5058654084a68173220c2d385b48047008c0098ae115c60b1416384ea812f1d2426a8393000616d203ec0450c6a1a6c0c440538d9e01f2011c3e10d9e0b640058ae100462dc428c870d15c60ebc04b8ae115c60ebc00583e10d9e008c28c870d16e22a3436b896f00a62044360409789ba1ea44b7805310221b02029c1c515b5008e57086cf05b2002c3c0804507222b8c011805300462b8400586cf15c61e0402284ad01aa0b1c04b8ae115c60ebc00583e10d9e2b6c40881c5004625bc3c080450172185419984c31216055434a81db0cb6197432f84670a560c440b08924812f025c30a8a3d09d5014e26e8053147a1854134809680fb1c9403e864480472b84571802305b21b34288405385b213742888391008a130c52781d10d31008e5708ae3075e002c1f086cf07221e040228a8d095a008c2bb80970666055434a81911cb6140457086d31c1a002c1f086cf12de38840228ae3095a008c04b8d85191207ac3c083330d2a343c68b863709a205744f7891710e6356c2c884bf0cce1184339839f02aa0e442bb8c751d322a3436b8f0d075e3b7416c84db12660dc416285bb053a2b6c3c3843b038a048c206853b0a9215fc10688791c2a33ec32d814f0cba3ce423380010622014c144419180d60c44233865d15b607143a486310cb5014e2ae8052812f0ebc1c882d9016a293c263837102661a6416282c706e6074404b833a80470f84367800b15c22b8c3c080450172130c0118ada81730e4405a82670e76038404280b915b50636149832a8173121c54684ad094606e43308635031a06440ca80b883bb1a940f8402395c20ebc21d82d9098a080c09681dd0982008c0b443e195c611941e282d9018d0f3e1c88216876f144c305439385b206641a886e6869b2a2c36b418b829a062a17ec9b914490bbe39a845a83e3011431a869b031907860f081f085ab285c228885e85231b6c572421784de1e0a106c4970fa226e2005c6cf0015073e17188ce839b2a1c73241cb85260a4410b416d8f022a7c52f860882b3169455481ca82a312ac1c9815082af290416a40899c2a0222029c15900a5053e7768e5b1c4238a44ea8157132a3bf477f810d950e279c4f285490e7d032626c850f0c8902e61e785d480f301e408380f080171784005408989ea1a8203dcae3075e073a026cae50fca2532005c81115c22b8c56d878700f63cdc57283e11c1a1a74687800b191207ac68b863709960e8c044875d1b0a11843ac804d008a09b41c8899f1e1a3a643c0843b01aa25bc71085010ce633ec00389fb1cb626e426d82d7073e1ad448389ef18ea245c4398679017202cc2dd85ad12ba048c07c83f908920d940828c9d01e603ec6ad8e150e7e18fc2928a871cc6)) (q (ReplayFast.packedGroup 6 0x19cc1cf86771e1a052c3c382d71502204403b83991a1e01ac04e40419b0a383463a846b097e33ec1c084d1074611845718adb0f0e01ec79b800b005a0b5c26d8e5b009e2a0401186db1cde32241c88f0d008216842ce842b078e24cc4b78e2110221404339839f0cee01dc1c48399193e32742d381311a1e16e42f9879f0c66285410280950e920a8404b409d8db61bd42a285df0931025e1e984e880ef0b5c26d8e5b1d3226e435a89ef122e21cc73d8e9111420e74429888909ca27547148e1500d621e2020cf0d191236147068c7508d612fc67d838109a20e8c2308ae315b61e1c03d8f37001600b416b84db1cb63a643c08e6f12de035471085010ce60e7c33b804115c6013c3c08a151042289c3458077076a0ecc04a87ed0e0a1b1a03bcae315b625bc50a80d5072210ec01187810b522044224844f02f606040c1817f058e267c07880ef0ab60a1c0c3836500ee041430582a10a260ef425980f88083343c1cc89b90d6a27bc48b88731cf63a44450839d10a6222427289d51c52385443c80fb01e6327402080df0a3a233a03dcae1090e2b8c1d7804f00260b5c54080230db61e0456d82bf038a204403d809709f2052c3d08009153e1ea40b082d1149a14342f3893d0a8e0b7c0e5826b0bbe0c8a04bc02d15c6002c56d82bf18ea33ec03d8e99009e0ebc78681c508761e1c3c0839115021b6c6c2809d1a1e12343cf8633147a025a04ec4db1cde140472d8e0d1c4211ac1c084d102ba27bc48b88731cf63a4425f83a308c219cc1cf867711420e7476e884f1dda3bd43468c891ab60e644dc88791c2a38a44ea84e511123b843c98ef10af6090c1be80e50a963c044698eff0caa02e41d54079954a1002016cae1009e286403c80a714ce2a043c08ae307c602742ce87eb078e0a741c88341000e0bc40168a15104202543f983070689027653385690db61e044bb8adb000e10ec51386c702d622440bd802f07f101e602785690f02004c4bb895115c22b8c56d804f0f020ebc1fc843b02d629540bd817702f20a3c00386a507720e4403c404f95c60b1416384eb15c1002e0658ae3013a002c02782970311013e572855d078e1bfc159400b813a2b9436d83d709b639bc72d896f1c422aa451681130a0219cc1cf86770b4a1e0427c892301962b8c56d8ae10876322476e822709861e8c6c28c7508d6343c68b804f09a21e1c67d839913721ad44f7800b04363cdc6ad887900ca39ec7488385013e054c35980cf02aa3c3426d8e6f1cb611ac68b804f09a22b6c3c38cfb073226e435a89ef00ca39ec7488e211c1a385471489d509ca02ec42787111dc20e0c32483c3150e3bb439f8ef51106169c06b409f8b4a1e045728aa9101a1b6c2ae822709861e8c22a83c7013e219448483ca83132b6c57081738406073a0aacaa905ae20340388a810db60ddc3a287bd093a231c1a98909080e21644d3824d0a7a2194415816d054d033e5728ae10db6282c04f83b50389032e5718adb013a2b945548ae1087616943c084f90db6089c26187a3145a002c136896f124620342d183e912a20b5c1c8851302aa033c0b984b916321c3c2f582551242032c22a41738b4a2b8c57286db0f02130c00587a31552089c56d8ae10876055427c880d07220b5c540826d02e609541fe889f0e1617ac111892114be29641a2838b11e105ce2d28ae50db61e04261800b0f462aa4113880d08aa0f1c04f886512120f2a067cadb04da2b940cc825703120ff40b980ce819713a4065418995b62b9422a80cb107a05ce354816a82ab2b9436d8a171416027c1da85a8813f203457283cd0566297c222409d95c225bc04e8a2d0b4a1e043678a5b0b9a1a543458aa715422b8c1d78adb087610c40c18181101a1e7c3678a1505b2121c26e88f708e62a340dc87250e4602140ef842d0932216c1cd87e701e225c4384409d813a2b845718aa905b21b34262409d95c60ae41dc8d0f15b62b8c3c0839103121b6c261826d013e2b84571896f0db61e04261839115b636141d7843b1e1a10c4224844f02aa1b6c56d85a50f02299c096809d143215a41b7882312ee14e43058179083d055603d85a515c62b6c491880d05b2121c21d81731cb63bb426d8e6f0a02388463a846b1a2e013c268878719f60e644dc86b5097e0e8c4f7838f0ce6383448b890f0cee356c43c8e151c5227540a784e501760e743428edd15b610ec26d8c7519f61e1c737884f1dea3c140c5857b0946090c0aa828283170b64366851083132b840c48ae282e71e0477e8eff02e6109c001850d00420f4c0c6409f85b223d404f41898d9a11d20aac3830c920554543417395b6150426c8195034e144c0b5415599121cfc1548706829716640a5818a829f39bc34981371cf5053673784db0ced04de27f86970a6d04c664f85f91939043e0418391131103e61de892d052903de7378e630d261d02070c391115501967108a4100c9033e15d8a76815b028405640c38bf21aca060c25904da03fa05fc12d0f7501f66b887331add0196280887280a72b8c22683a707f1013e3b58380809726c43218a86806f008c57182c7058a186a011c04b006e02dc011801315c60bb421582c70d221b7418d82e880972b9402280370b3202dc01186db0b3a16841e383cf150208d400580650e9d00de0118781009e2b9457080370a3e) (q (ReplayFast.packedGroup 6 0x1b9402541978fda0052025cadf016a003c0e08adb004b2b7c11f8230802b0f1c50a8094801f00540078ae505b22b8c5708ae5075e2b6c10180250981003e00a800f15c62b8456d827704060ecc2dd400f95c6351c63a86a31a9e396c570849b002a02d423580a301d236144f78225032e0e7c56d8d0d19f60e640fb84db001e012c77680411cde1cc476e8157070a080c2dd8ae112763c3426d849b1dba396c1d9824b051e02a41b28e990a6622840d589370bd21a2404b811d1cc60df473b81990235012e570843b025a36146a38add03b6012a007c00f15b507de56d820315c22b740fb82c1002a126c102800f15b508160f88a150fe216ec05783b3102205041094201818a022449585c283ef005405a8ade836708540ed401595c60ae400a4081950628543f88633078e273200acae115c6005457283af05b21b34237401595ba005456d8ae30366081410b80a90722020c16b808104062b8424d8371058e1a6429685ad0496156c189830103ee08041a1421784062b8424d81fd05c6084c1d9869884270b0419a84150fe229fc50a8ae1025a10ec3b683df0c3e0b1c3f580a50a5a156c1b4820d8c6a024a102c0810409081e09f820305c60b1c1434205827e1a620d9cadf036610e20fec7f1142a20440a041eb8bfa13b200acae31cb614047108e0d18ea11ac6a380a302a61a8c07484cd0ce60e7c570849b1a9e343456e80151b0a27bc56d843b025a003c67d839903b6136c025ceed1c1a388448b80971c2a2b7456f82c103e2053c76e814d070a398c7378e77149624dc3448a1515021e7c31984f70fb63c346c28d5b15c2012c74c8795101a248c11082530f1629ec0b782810a2607ac015883511b61d22025ceed1dba2b846a3888d1dc21e4c778877f11a63c0432a84d9116619243bd87df009507c63198a1503e1003e570849b074e1db421d83f108610036006800f0d3107a62f488ed0afe04062d38982802b2b8c0f48adb15c204b411f843b15ba00ec15b849b002a1e7c50a86330fb604040f5cadd0a361afa080c10103d6188a0f8c44107fd07ae0dd859e83d32b8c570849b15b6080c00a87ad001e167a0c0c679111a19fc0c041e78d12124a0efcd470c8619d41ea41dd89b6068a0edcd5b1ac623b417d85e883972b9454181ca83b32b9454188de839722142cd41c38e52201a05dc94b0175062649b8188836338847068917012e070a01ac391006906263448189023a3bf477f837d084e06c408d41c39c2a05340a7818c8373292c1c2818a82ff04740bf40cd8afa0334526419d95c60ebc0fe40f3833a0e02075c50109fd00de075800b006e22040798ae515522532079cae301d6002c01b8ae1075e03cc16282c706da1302079c5611102299c28b8822806f03ac570800b006e2b8c07983af052106c61b08198806f2b6c570803715c610ec22885a8806f2b840758adb101a2b8c172843b00161fc449f80371552225436d849d06f616a416a886900aa189201bcae515c62b6c570800b0fe203ac49f81c5006e101a0cac4db0cf2275c1c28194832304740c8417f82fe0ce20d1c67913ae06320cec7d10c1d030607187d101810626344818883033b840bc815d0f2604740c041838cee27bc33f80410d0a1cc408e88a1126e060a0ccc88d0af63b843c941979c42140433941958d0a228408e893703230ce4782817e831b19fc450818b8d0a24dc0c4c11d03073c140c0c37d02ff15ec08d417b9d1a0e0a0bcc3950d0d05de1ca8ef682d7213c343415d909e3bda0abce7b0cf5055625f866682a712fc1d1411d9e6e160a08dcf370c9d044e499890306e1043e0cb8ae0806700cc56d4109801e276a082c23515c903460688ae481ff09ec572407980f22b7a008c011021d03ee15f8ae281ef1a0457040f3875e0f02072c117040d02060db808081bf070c08e40cb819612da06bc43f0551033e0e186b880cb055c03240cb8702125a061c3d5039903061af89e8812f383404b40bb8a7e1caa05cc94b10b902b6545834d0235029e36782ee814b0cd42e2409f93c60bd204ecd5b0b2216ca044c50b0be20f6a02ec50d018500b621984490861002e5718adb001602d406a82c70d85002e0168069001501067068e210a0225f2016cae115b6014c005807b005a010455483b880931d2c363800680832b8c15c8ae1001600b40208aa900f5010616b804909b639bc72d8d85191207ac67d80e309a205744f78e0d15b61e1c01686db001601ec02089b910f2022473d8e150b22356c25f866708c213241cf867700ba012401686db00162b8c009809e80bb3b7479b800b09b6396c776802d0db62b8c15f809d00ba3c3407b409f890e1d7c56d82e5072202841bd89d301820422024cae300162b6c21d802d15021b6c53384bb076a10c4217807b005a1b6c53384bb076a2b8c005895707220bb4050803515b60b1c05282e508760c7418f828f009207e410980ac805b002c57182c5058e00b204ec391014200d477e8eff137622cc212842701fe1c94056826d1345025e70a805c808332244fd85a5008101ee050875a80ef1a3c543404f95ca0b6426e404191e6343a016cae501361454210400b80162b6c0298ae080172b8c15c8ae100f63cdc016804f0016361456d8cfb0082136c7378e5b15c61e844b785011c1a31d423584bf070213441d184611c42) (ReplayFast.packedGroup 6 0x6bc70684610ce60e7c6448eed1dba077400d8e630582025c68781e882872a044998b9b154a28f406780df0c6a07ac26a800313c6277413a8748802f003456d81a715c2126c72d81a501aa06e421d8787025a2aa474c8f0d17362a7c55284db05ae20441038d8500d6356c54080170b4216745bf8759078e006c77e8089135a084c16b85bf00e200fc45983bd03cd005e72d8d85001a034c4f780410a02388463a846b1a8e06bc70684610ce60e7c16b8ae1093610ec0968eed1dba005c129865302fe11e467d85130d5206ac04b8e6303ba02242a081430b8d005e72d8d85001a034c4f780410a02388463a846b1a8e06bc70684610ce60e7c26d8c891dda3b745708cfb0356025c73181dd13ae02241028c9f0b86192c1c4850d002e1502109c5130a1a254c305401b8a02388463a846b1a8e06bc70684610ce60e7c0068d5b01a627bc020867919123bb476e81a3031a398c39880971cde07c468780f31a9e358c00d414382860082103c0b504ce0b1c2c741a795c210ec09681a5075e004c51e8a3505ea071440880f70a760a4c05e8021135a0a5414f86a502fe0edc0d3420589b619e406141d5950e005c53a4101877a0752069cc8918ea11ac6a380a301d219f408080c100fa256a032c06501a507de63a838119f5005e001801682df15044dd81bf144501b6570812d09360f7c14785990d3e13e40b7821100da0d6c10f8a7c83d70b5c24d83870bae0a320f3c35103a9077e128844306f212120dfc92f126614ca080c46b1a8e028c074867d0202030209ac32d09b605ea098c0bd00ad038e6a38c8901c6353c6ad8d6318ea11ac05180e9026a0d8c09884b08357351c64480e31a9e358c63a81ab11da139c00289830b4e12c20d5c0e31a9e31d46b188ed09ce01f40d541b9857e2b8a02dc53500b603c202cc05900da0a2c19488330a6106ce3728add0f3e27ca0d7c0a302a5066664f8c9d0a9217ec0f54191925e15942f281fa82ff094c0b74177900a0e9200bc501002d05ae72d8edd15c2065477f89e7084e0d8433c867f02bb3b7457089d70c96228444689371dc20526344879302fd034e70a87311c5222844ea89cf01a50516540849f0c06104c2f14143852601c445d8324812b0254144400d95c60afc006405795c22b6c0968056823b2b841d78adb01ee0bd405e843b025a12240df823f00ad046e31a855a812b1fbc04a41099cde398c0a781b881b33b7457081570c9219fc15686891dc2079c3c98ef10caa1dfc7418e8506b23c0447388b281a719e4446867f02ed005e4c88d470a82136400b819081873b745708eed114224dc1ce8689023a0df408d857b0f263b8426d888c807b351c63a839913620522006cae1001a003e5718ae50d9a09ca006cadb15ba06cc006800f074200e45708ae3074e0b04096843b081a106c04040398582065c052400d801e06cc006803915b62b743cf86e515c6004c4948ae109120ebc096843b07be0c7c366877280732b7456d8ae315c20bd40008489075e24ec21d84a90d8e16a416386cd053603643b8871d0ab612b40468143028a115a006cadb001e06cc5718ae10876030c25480b5025a08fc0fb892f15ba0b0406986570eca1d9c3a68185056e05a43f285cf0a2615942af81db064200341d38893047600e42d484fb130a00f422381ae81a7003c0d980c315c6207c570843b09522b7450a812d047e07dc49782c10dca1e7c0ae800d074e16a41c8882108161024202810901a505763138add13e6103c3198743078e15ac4088295077a12943dd40d385d60cf2065cadd032e034a061cadd0366003c06182d301960f8c36340cb89e2030e5718ae10876003c0d9812d1dba07dc2808e2118ea11ac6a380a30d4603a40a98e0d099a19cc6c289ef122e243c56e82c10dca3c346a78d0d19f60e6406580971c2a05340a780c30cae28543f2815d08d20e9c2d4816b1d322aa4102416b95c210ec2d48edd025a063446b840c82bb2b740d981f70582003c32b87e51c1a14047108c7508d6351c05186a301d2054c26686731b0a27bc48b890f029a385404b814f070a3224737892f0dca1e7c7868eed0c660f8c36387eb0abe15540fd816309b2062c0ef8a470cda2a1a061c1f71c1a14047108c7508d6351c05186a301d2054c26686731b0a27bc48b890f15ba353c6868cfb0732032c0a68edd1c2a025c0a7838519122b8473781b30dca1e7c7868ae3001e17fc5548aa5153e3a644508a150e86030c26d8eed08d205ac08e837d023615ec782815d1dc2223473b8e65150e081c53140c39dba2b847378c75031a066477e8eff0342150473b89e311b2005c06140d381a61cda065cc890bd2032c64f8c9d110617cc335420595c20fc4301876c828f051c17c8ae3027e1a620fbc2b915c5077e78681b101523a62075ce21148203ac15c8096837339dc0dc41779dc205da0ccc67f114224dc344818d023a3bf477f837d084e279c08d8357033104c60988674803717a40f488ed0afe006c09889a48053099405a8028836706cc57141db832e122a0a4c2bd0292077a0d9cadf0a862b6c11f866503761a62095cae1074e126c1cc857f19f2220c2d3843b025506464d8876f0c8505e621a860d086105de0bb81790321032e0d98cfb0195038616b80e083571524258404b8bca2542007cae315c2003c0e08475001e)))) (q (q (ReplayFast.packedGroup 6 0x26b44f28016805b1e841078799002d00ae72d8e6315ca01ac0d18aa91d31005e24d812d0b32040c00b825302fe29ec0b8803b0d52144c0f5893303f601c401f8100802f040c30a8951022600fc32840099e1a004400681a5003614047068ae118ea11ac6a381af01462b6c07d80d507f2388416381e71b0a07dc2308d4f01d219cc4f78917121e00ac6c28ae1087620440e2812d15ca1b942cc8a811dda3b746ad8d63001207d40c8842f1d320a4c36f84d9006606c4476807d14090026570812d0876064c408844f15ca1b943d0859900122a0476e8e5b0936136c06b840d008201b433c8aa9153e3a640168e6f0e62063477f81a10426107437989e3054619c400b403383ca02ea016c94b0fe215e422f82d480372b8400d8ae30d9a09ca00dc011001a06942cc8ae109122b8c1d7802d15b610ec00d82f501ee1b3434f8130805b2b8457183af001a0694176801115b610ec4c380d507f2077c227806d05ea2b841d781c5127606941768391034e050c2dd8112802f3bf477f816f13ca000c14a8103007e1722008cae300222b9457086cd08e90046571800d15c2005c08c8adb002200ae0b98ae0802f00b40068adb034a1b9400b8a8100860bfc1da8ae107f210bc149844f1e1a14047068c7508d6351c0d78d5b01a6133415f8e210ce633ec0718917121e04b432081930f0e00cc1c88e6f07c632247768edd01aa204416381e70dbe36140d58e15012e05340a78385007a069437283e315020bfc4b687eb15b60b1c57080d503ce21f41498641076a204436f8f0d025a0e4415f892f1dba0444448855f0aaa14e40a2859b03f61364042876d14ba295c0d880bd1d3208841b78411112e00ac08380470c1500f607681051a1e23fc01e8869150e291c0c580d706160c5420e81770a81010e0068017005a00cc5708adb0c8206940098adb05ea2b8409683af09120f7c05e82ed023a0e440d280d7063e0c2c18a804304a612f43b9821108da0142021c2ed075e122456d812d03260e440d286e50c2a0fe413686cd03f2113c06780df033a05f40ba805b0c16010c146403395c200340d28017005a0afc3728a81125e1fc424d83a115b604b43208033020a0bfc0e5880f0b42141c1da898f112607143b68293017a1b144cb88ff14d20a541e4829f04a60842019c1a502b22b6c17a8ae1075e03dc05e86410bda0694009812d03261b9424d80d704060b841858315058e1b3402b85110a4e039c13685a90b160e341b880af0ab618d40be8175082e016c30580430b6900b60068ae115b6080c01681190022073a016ce5b15b600340d2802d0aae36146ad80d313de0afc02080170026169474c8f0d016233ea016cadb04060034570802d023200440e7402d9cb614044b78e211c1a31d42358d47035e00346ad80d3099a19cc1cf8cfb01c601040198e6f09b6245c56d8017034a322402c8edd1cb614044b78e211c1a31d42358d47035e00346ad80d3099a19cc1cf8cfb01c601040198e6f02ae136c3988385034a1b9456d8ae1002e190477689871b0a06ac04b8e631cee292c49b868915c20ebc07b828f130e361417a82d709b604b40c98cfb01ae1e1c24d8e5b1912351c78683f9005a1b342278057033a0374085825306e60c9c2e681e31a1e35bc158813503fd016602c8203040d01666c281ab1c2a025c7868edd1dda1cc472d8e631cee292c49b8157070a2b846a38c7500d6052477e8eff1dc2279c4f2842502f6152442b80770c9100ce00681a502b23a6472d896f19f6038c0208d5b002e030472d896f1ab633ec56d800d130e36140d580971cc62b841d780f7051e0b840d281591d32038c020812d002e19040c985011c42383463a846b1a8e06bc06984cd0ce60e7c372820301ae1e1c24d8c891dda3b7478683f9005a0b1c366844f0a22015c07382530a4e2bbc2e6826d071a0dcc1ae8d0f00b20dc44eb803d015e16ec4508a870ab6037c49b864b02fa00cc06c82ab01e10306060800d15b6080c10340c19b0a3c34058ce5b0356025c73185011c42383463a846b1a8e06bc00680d3099a19cc1cf8c891dda3b740ca8efd1dfe136c4f389e50cf2152433f838909622b8477f8efd084a38847768e0d0356025c73181d502b901ae72d8e630cf204240ac8e99032900860f6825f062e154c21e4017802e0f8c497800d034a2b8456d843b025a2e6c54f8aa509360b5c408806b150203045bf875908561fac18a829d09be18c41ee80b113ce278c4ee84f713ca13f414a850d004222ec2df40c1801a069456d8ae101aa081c6c2843b05ae01ac6ad80d313de204400b892f037204b454f8aa5018203ac062808903f6159445d802109b103162808ae1001a069456d81b91c4231d42358d47035e383455480d5040e3614230867305ae01ac6ad80d313de245c48784db002e006c3c38e991e1a32247768edd0cf207740c687311cde0e8401c8d0f19f606ac01e8097039903066c281ab19f5006e49781a6802f005c499892b16da2b6c06b8ae1093600340d280d5037210ec3c3812d15523a647868b9b153e2a946448d4718ea0e440df84db05ae0384368842b02261a940358d85016602bc2dd817f0b5a257454081c50eda00b408580c11a9e050c00d8089018a22cc2e48797007d079e05a86c28037356c6b18e5b001a034c4f780410a02388463a846b1a8e) (q (ReplayFast.packedGroup 6 0xdc44998ae1087601cc096823f0df2005c0b440399b0a0b7447989ef1912167467d891701da04141cc890f032e396c02b846910f20192015c03307222b9436d87810f3e258416b837112660b04015802911e616740cb80ec805318cc3cf8a8110420e4450a82c10db601cc13284cf102200e401486e9019603e42b987230e3d00a61c880b504ca00e416b80f50052017454080f9054218641e984e903c100e60a5818701e900ce570843b05822b9401983a70b520fc4206812f055e03fc20a896b12d20f1a019cae514fe1fc4570843b142a0b0436d833501fe10541da896b078e1fac14d83690b3e07f40918963041a1032015c39115ca1b6c3c0808309721e7c4b08ae108760e9c16b833f0b5218741b883ed0071008e1718698801b009401082c100262b940048ae1001629fc56d800d15c210ec1e1400d866a07c407f800d078d008615f85011c42004c572802500121b6c7068c7508d62b74687800b01e613440a98adb0f0e00842ce85a10aae3614230867300821d6453f83c711be396c1cf802315ba2b6c57082e30065008e10489ef122e008c43c89b9073233ea011cae115ca014c00586db015a008c7768f0d153e2a9476e8e0d1c2a025c01588111dfe06843a983cb135624e40534041857e2b6c01280210b421674004801300822b6c56e8ae105c600ca020cadd15ca002c1e380d10c621b6c2478a5914be2a0c231804115ba014c570404180460c3450888110716232c1e5402195ba2b6c3c38c7508d6343c07984d102a60024012800b057e14047108edd1d32004c5728e0d00b23bb40118a7f000e396c0368aa5153e3c3403f8d5b04121334339839f00422b740388ada804336144f78917008233ec1cc89b910f2385404b8e63005600fc4088efd1dfe081401089e7033202563258c8903dd01fe56e8adb15c20b8c019406d802600940048add00162b9402c8a7f000e396c15f85011c42383463a846b1a1e03cc268815315b61e1c67d839913721ad42668673073e164403680411e1a3bb476e8e9900fe356c6b1809515ba01c456d40959b0a0ee44768c89012e398c0ca8efd1dfe04340b5407f95ba2b6c57082e3006700cc09d869880670ecc34c400d95ca0a6c00683b50065016656e8adb00a62b82010c7f10f02008402c80b8805704dc26d802a80ef33ec63a8d0d07322b741c08adb00ae26e4644814b0cd501c605a82670471001e5728885000e22a2036c9ef013a207c6c2406b878e025202dcc751a1a016a012cadb15be02d4012405b8256015a025c6d50fb61c9c39087a90ade0ef454084530a460584066850d0bce151c4a785d90d7a1bb201cc30306020f9a001ce990096077426c80030bce1ba44a8893300e21f82019c13b0b3d00b616d8992800f1e0400340218d9e1c8c31586388027006c02d803315c62b84010806b00260b8451a8a3d075e09fc01682e715c100b601c87f115ba008c56d83f9005a0b240578113034d004e02d801300d72b8c23a8ae08043002c1398aa5147a28d449d8add0d9e1e7c01082ed09120eb2010c021002615443198a150a1a146c393872109aa058c2ca82710f9a1aca030c91312161262025c5630095016e5188ada80930de4124878c80672b6c019801b00d601840248ae115c624ec03e404980d6012403082c10066006c36d878100da01dc03680610066006c035804915c2051c5708ae3000210ec1d481590db61e043cf8a830dfa258450a881114660e6c170805b096a04cc16282c70b0216a425584030ab605e414d825d01d901de0f88335091a004c5718a150fe200040528415016a1bdc1b48085077a2044519807710b501f636d879f0f5101de1cd84ce80db0184019801b00d60124005806d095e2b8c17686fa80db2b8c570893b15c62b841d787810876000450a80130db61e7c2ba863315021b1c27b829b0aba167c4a8812302c60a5424487e701260f92030cae3003601ac56e800b00662a0c03087f100da2b841d781c5132e0bd2036c01b00d62b74005804900c21fc4019801300462a0c571878115c20ebc0e28811080e1d4c4a4893910ca0ef429e83c90c8a075c2f7816d0822027c153406195c6006c0198add00d60b8402d800b058a14241dd844d02b21b6c3c0813902a20184130822b00d901862a7813d0cc616ec030828d05c212bc1c883d300fe0a641a4406d8b0210d2035ca3115b5019e499892301c1016e23f84a108f5016643083bd020617d2019cae300661b7202bcc750d46134c4dc8c9f193a220c2f9866a80a3177c22e4049857e2b8a023cadf0f3e0c22021c55d085100fe26d89d6807b136c33c403b8d8e06ca019c2e1078a1a6403381f8805b2b8c06a843b0ada0b1c08d40218f3e18cc50a874880371b4c00440178a261702008c0c308d20042006c6ef11361802004cae1001200340298ada80233b740c08ae080130b5c5718ae100120ecc063800d15b62b84096800910222d741da801b15ca069437280110f42166400b83e305a616f40c88049153e165c270828906aa137c31880210c0d005e280800d15c22b6c4b78e211c1a31d42358d47035e028c008801b15ca00241da8b5d07620ecc67d838101d213343398d4f0f0e0e442dd88111e1a069437287a115023bb476e8e5b09b60e7c1038d8513de245c020802d142a343c1cc85e91c2a025c0158efd1dfe) (ReplayFast.packedGroup 6 0x2ac12383bf0daa01a43d4400b95ca0cc400882cd08e2005a002cae1001e00945718adb15c210ec254801515ba02ac12383bf0daa204416383970fb614f400283af0b52002c21782930045002e56d8005002a2b7436a80ab15c6091c25482c7072e204454083bf0c6613dc24c805108a602141c880210035001600a8add0daa02ac5718adb048e2b8421d84a9058e0e5c4088a81077e18cc27b849900a21f6c3948027072228540148013005a00ac3a186cb0c2e1a0c0058045035a001407e828d0ace04a4471815a805b2b8c56d84a9058e2992015c7670cae19640264013802a2b7456d8ae30156091c1df8ae107222044163843b09520e5c36a8a810c6613dc24c805106f601ec010890900c2127430085d7076a0844094801280531b54229808515c610ec1d385a90812101419f402795021b545718adb0952005456e8a150c6602ac12383bf0fe220441638141072e15c43ed845309ee0f6405689310e421cac04083c71272252446489d9066e13b439c8605153e0b32012c2b915c5008e49780be804302640e1852e80370b641238ae10876121c1d7875f042204a4179828d004e22b200bc6cf0aa1005601b8232802706140f5400d95c60ae4001400b8c661c9438487e70125002608a811f032d001e2d5800395c6000c00482c7058a14b2001cae300121b345718ae50026002c00182c103e22b841d38a830012070450a863308820f1c56d87b70876106c206812f01ca1cf420a861f0902120a001cae3001a14047108e0d0036164463a846b1ab6055456e8d0f01e6134410484cd0ce633ec1cc8adb0f0e26e404e8917121e00546c28879012e385409b803d0016004c57281591d322a0c00481c1000616642ce85a11e1a322457083c703b2396c731803f11420e7476e858d1dda077477e8eff084e26b4047818903de192a001c00d0a023884706801b0b2231d42358d5b02aa2b7468780f309a20824266867319f60e6456d87871372027448b890f002a361443c80971c2a04dc01e800b00262b940ac8e9915061e040038f0d1cb6398c01f88a1073a2b842c68eed1dba063477e8eff084e279c0478003012a062200acae3001206ec0de86988017002c56d401183a607442cf400b80162b8c36680088017006c009800b15ba2b94008807d15c600240db81b50d3100460088ae3001212a4163852c80232b9400d801300162b7416080151022006c006801300162b74572801715c615143cf8ae1074e10ec73784db0a02388463a846b0d4613440a98e0d1b0a1184339820913de245c48786771e1a021451682d7142a3a641c8804b0c3a322402d88791c2a025c075814f002239dc7318e5b025a0c3a00aceed00421674408801b001a004c0058add15ca00240e08edd0a02388463a846b0d4613440a98e0d002e36142308673041227bc48b890f1e1a28b474c87810b9a01e454f805300660052010cadd142a0f1c0cb803a802f2b8c57280170012071c0e48698802f2044009800d0036002c004822d0452005c3b28a8115ba18cc3cf8a150382114c02584f70722021435780ef00ce017402280f8802f2b74319879f142a18a41c88505008a0dd200ac8790361004e0048ae315be0b141638756802322840088ae0801b0afc571400995c6004c0128009002a00345728aa915c2169436d88f30f0215d456d86590cae0fd400b8923101a24644a28935073605640058a150f3e02d40108ae1009202d412e843b09520e9c2d482c70896111c06e802d0b3e156c03a83ef081900860ed80290c66088c02184e300fa1f6c52f850d052a1c8427740178876140c401401595ba0094006801315ca0564005801a801b2b6c01082bf142a004c5728025001a2a7c55282c100121b6c3c0801700160e4416b8a810f3e18cc011803902262044020802b001a005c1c882d700262b940128009057e008456d879f004600e4089800b058200a401785990b3a1d8c00a86cb14a20114092402f857e14047108c7508d60024012801700161a8c26881531c1a3614230867307220b5c0098ae50042003456d8781004600e41b888111dda2a0426d8e6f1e1a2a7c55282c11dba3a6451380330cae015c570843b0db6299c096831506321f9401783de80af396c029839f0d6a060a015c74900fa154427b8683147225b41e38721093213bc015855d048a2542029cd0d18ea33ec1cc86a3142a015c03b89b919120a7c11740418a1a1d0c0b187630d6500e6319879f15020b5c410839115c210ec50a82c10db602dc05780b30b5a12a440886990ab6048c206808d00721fcc3f3833f068e082c3a883d2807305044e08093002a28e42ac402385ae20841c88ae1074e0b1430e8023074e10ec05780b30ab6102c2d440178042285401282c100262b940048017066a1054035859d10f500ce3c080890192143428d88670a8e1aec100401780262b9453f8ae115b610ec01280210582002436d83a70c6600cc00b8ada806711041e380810836103409782af0e7a105430f86d8805716743f583c706421f02011c371060a0c0c180824b03f1005e09f8022801b004c0128009057e008456d80331cde31d4235800d0d4613440a98d0d058214047108ae50db63b745708e991c1a136c786802b041213343398039057e003400980250012008456d802b15ca1b6c540855107221e043cf896105ae))) (q (ReplayFast.packedGroup 4 0x127c0768ae1074e0b141638757002a003c57083a7058a0b1c3ab80150eda0fcc4c0400f8eda26041fb833c800302141b6836b09e61b945408aa9057e2274000801d0b362b841da849f087610c400783eb0ed9003e540859b093e0cf41f6876c800f001c572800f001a06a404d8698800f003400386e515020b5c010800f049e01bc1bd80a10062035c193834f06960f4c09380910022006c15a858b0031004e037824f003a166c1da849f15c21db40488788800f07d400680a111162aa4003801d076a1b94540859b093e2b840128035031d001e163800d049e07d415c809b0a2a24bc4068ae1002604b4167800710d201540508035051a037c34c402595c210ec09685b10ed9008e14e862d02ce1a6200fc01f15c60ae4001401f95c6001456d81a9002900765728a8108b10046045808703e5003e008800e8033007c00e8019049e049c0f9821d0aa20a12010c49b15c1006e00f801d0336086200bc0050c76135c1458756802b0b1c16287570d320bac031842280270bd405e80f68023001401b8ade801f000c15c8ae280172b8c0028adf006e2b740348adb0f3e1b3c319800b15522b840278a8d0dea13dc480800515be00dc0308adc8017001456f8037008e2b72002cae3057e2b8c00a8add15b600143918ae100162b6c002801515ba) (q (ReplayFast.packedGroup 3 0x243411186f111dd00060038add01521e7c50a8001001a0a6c34c800905361a640908165023e044408b800d049e001c56e80a90c661e7c1b7836706da0ae44088aa90fb60884540800f0d3206a4006400f8446153424f827d076a092c14980111502247452e800e8023036c009400983522b92000c00100221f6c0048a81033e1cdc363896d02bd0046163810e801f0e2c3dd400189e6056400684f30dca2a04554800715ba1e7c1b7836d00021b1c007801f0586212c3668022801f001c56e80010d8e003427986e50f3e0db41638ae1001e222c00b8800801f001c56e8001001a13cc3728a81155202141b6836b0b36) (ReplayFast.packedGroup 2 0x60284001894300022b8a001c00305722b8a000cadb00022b7c0068241037606f434c400180020b1c0874001800e2b7400080a90a89000600086e500020704042836f06da0034572800b00be06a434c4001857e20440038add001a02a43cf8001000a002c5728aa90fb61ea439284991212))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900000a00000801000200000000400000008a008000020040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900000a00000801000200000000400000008a008000020040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900000a00000801000200000000400000008a008000020040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 75, 85, 87, 91, 122, 157, 172, 183, 205, 207, 228, 231, 234] 0x4900000a00000801000200000000400000008a008000020040080000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j15.mp hpred)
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
