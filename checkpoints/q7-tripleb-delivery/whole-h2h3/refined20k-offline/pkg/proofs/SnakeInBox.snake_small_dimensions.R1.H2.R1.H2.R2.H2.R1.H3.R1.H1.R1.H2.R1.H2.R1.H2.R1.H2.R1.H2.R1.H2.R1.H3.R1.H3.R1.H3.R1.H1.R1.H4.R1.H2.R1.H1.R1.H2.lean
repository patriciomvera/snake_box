import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c63867)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2d44e83d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5b036)) (.fork (leaf 0x1822c4568a9) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc39867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x17627c4e89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3cc728e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5)) (.fork (leaf 0x1822c4578a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021c437869) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45a899) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2e45b897) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1722644a889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4d897) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18628c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a895) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a453889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x112a23)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c718a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb355f2bc)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744d81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023e470881)) (.fork (leaf 0x1822c4578ad) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45a899) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2944682d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432849) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x73066)) (.fork (leaf 0x1622b448831) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61dc39833) (leaf 0x12689c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3346288d)) (.fork (leaf 0xe21bc3584f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xda19416825)) (.fork (leaf 0x1ee2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39837) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239452865)) (.fork (leaf 0x1762744d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb155b2b4)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x4e01c)) (.fork (leaf 0x1822c457831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1d439853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2644a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xee1cc33863)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x10d1e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d45689d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43b839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10ea1b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb5563234)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa33462845)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea35462855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746689d)) (.fork (leaf 0x1a228448889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19626c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x15222414809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2b45288d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232462889)) (.fork (leaf 0xe21a432829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x6a054)) (.fork (leaf 0x1822c456891) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744c895) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822f45d8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1da3446688d)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e2c45782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1762744d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee3cc738e3)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x102139) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0x12c828))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7)) (.fork (leaf 0x1622bc54831) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd219c32863)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21b435865) (leaf 0x121812))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44888d) (leaf 0x130830))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2e45b837) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e63ac71863)) (.fork (leaf 0x1722844c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b43582b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61ec39863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822f45a8ad) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x12223c46889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x106a0b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb4561234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3446784f)) (.fork (leaf 0x10616f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c4778e9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xba16c2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1da2f45682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1be35c678c7)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be2844f897) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c698c7)) (.fork (leaf 0x14624c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2102202402803004)) (.fork (leaf 0x1101b1) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc31853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1822844e821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x105603262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb255d2b8)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5602c)) (.fork (leaf 0x1622bc48831) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023c440871)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0xce595242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1d239c728e3)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61b43582b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0xe618c29833) (leaf 0x12781e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2d45683d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce38c63867)) (.fork (leaf 0x17626c4581b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xb6565234)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c53867)) (.fork (leaf 0x10f19b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e42c839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc54839) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232462889)) (.fork (leaf 0xe21a432849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0xea1cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a25449815) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2444788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2fc588af) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1de3ac738e3)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744681d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x102a03) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x85)) (.fork (leaf 0x1e22c4578a9) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a626c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861)) (.fork (leaf 0x1722d44c839) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744888d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xba1540e815)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x13683c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5783f) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c63897)) (.fork (leaf 0x13224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c629451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c71867)) (.fork (leaf 0x1b627c4d893) (leaf 0x138840))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11a804)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc56891) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x16a2b452825) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba3546685d)) (.fork (leaf 0x12e25449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a839) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1d639c71863)) (.fork (leaf 0x1722644b889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d236464889)) (.fork (leaf 0xf21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c69897)) (.fork (leaf 0x18622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x79072)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1101a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc3582f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227448821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb1d5c2b6)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21c434867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1e22c457891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1d439833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xf61cc35863)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc53837) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x10f1e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19226444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224447889) (leaf 0x132834))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc5a899) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb215429845) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb5d64234)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422744d88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc568a9) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ec35863) (leaf 0x120810))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x14227c4d88f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x6b056)) (.fork (leaf 0x1e22c456891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61d439833) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744c895) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc35867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14227c1081f)) (.fork (leaf 0x16e29c4b837) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62744d893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f42e83d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x87)) (.fork (leaf 0x1822c457891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1b22844c889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc29833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45a89d) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de3ac738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224447889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43b869) (leaf 0x12a824))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xb4d62234)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a26c4681d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x20238460881)) (.fork (leaf 0x1622bc56831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c4784f)) (.fork (leaf 0x10a16f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778d1)) (.fork (leaf 0x10e1a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d454839) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1111f5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc29833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d81b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb2d5e2ba)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232463889)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5a034)) (.fork (leaf 0x1e22c457831) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10218428821) (leaf 0x2023e440879)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac2682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235464859)) (.fork (leaf 0x11218d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1da3ac728e3)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc35863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be27c4781f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224446889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xda19426845)) (.fork (leaf 0x1722dc5a839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43a839) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215429815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6d66234)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22d445b8b3687bf1b4458e43dd95a62b7459b43db902222921ecc3eb17020fb20e9c1d303cd0f5e593893d17b624da1eaca7d1066091c52543d182ae11dc0d543cd914e2f4c45243cb8f3e2c8a1e3cb2115c21daa1e2c8f303c10f0e52e83c194fa0efe4198a428133026459085c5164d0ef647785e50b2909fe3fc887884f309fc13c81de8773079c1c1880b11590ec61f383ef010210440f243a1963a155438586d8873f2c84571876a873b07cc33f86768737055c1ff4399957a2a9a1cbc00914fe2b6c5814395963e22d445b87430e962adc5598b370f120e4e3c38382871b2af4560831a871327344e781e0870722e445981e686ef212c53a88a486e7187458c43699326266c59b4351928a0d421abc2f505ee077a1a8c94903cd0d3659084eb012e07ea1a2c69f139e19da1a1c10f0222079219dcadf164d0ce646a88d903c10cde17682e903bd0cce58c837d01120392198c28304d90c4e17982f103bd0b5616982d503c90be67e58fda84cb099470642e584ca382a171c2651c110b461328e06859f09947024225844a3482166c2251a3d0b2e1128d1c8593089468d42c7844a3462116c22d1a250b161168d10858708b468742c1845a343215ec22d1a1508c61188cf4857308c467942b7846233c215ac23119dd0ace1188cec8563002c67242ad84a63232152c25319150a8e1298c888543094c643429b827231aa11fc23f18b509d611f8c588487090c62642558486312a117cc3d04aa08bc617427384aa30aa138cb2915be09be40b8a0484db0db41ad426b8d321c02134c7070d0a1b5a133c1051635099670080011c05098e67b868b19f100ae58d81010056041a130c0890105091e4e889d303c108e66318c65046f16b458f423199d207cc675422d9a0e34240acc6a50d4e2c840ac8b28845733dc5b58cf8844b34541008d16843b17bc59140fb99aa334c6538b651951002e0058ccf197d002e13080fb04a6323c11a8c81048e31c411f8c61045608941168231046e08740058fd91fae2fc2005c00b17fd087610e8c0c846f08dc60b423184623092116c22d186908961128c44845708e462940fb84a608d409c823f0486328c6528c911926323463e8c7f18e631b462d8c4d01f608bc1158c2d185e30a460e813b183503ee61e8c3701f62c6a130c253046a04e465c8cbb194e32a412b8c9f191a31fc6358c6316aa319212bcca9194e32445af8c9284ab095460c81ed183509561158c1c84a7320c0fa8c84846b04e41238c6e8273094c12a8235045e08ac61f8c41187230b46178c29183a04e460d42558486313a129c23f18b9091e123824304723142123c23f18bd090e6238003189108fe62a81ef18ad08e61128235188508961168225186508b6118822d184508c611b8231182908de11b82391fae3f545f7423980162ff211bc21d181508d6112822f186108961168225184108b6118822d182508c611882351faa3f4c5f6423580162fea118c21d181108be112822b183d08961168225182108b6116822f1fa63f445f5422f80162fe2116c21d180d08ae1128c0f045608b47e78fcd17cd08b60058bf4845708746014225844a08ac7e88fcf17d108ae0058bf6844b301410ecb151801002e5888bf2801300245d1800a842b00245d0800a842700245cf800a841300245ce800a840b00245c9800a800f00245be800a800b00145a38006840300145a2800683eb00145a18006800700145a080068003000459f800283e7000459e800283df000459d800283db000459c800283cf2c5c5898b3283cb2c545888b3083c32c4c58b8b2e83bf2c4458a8b2c83b72c0400541d995ea002a0ebc827000d074e4118006839f207c00341cb9036001a0e4c7ed0005070e3f58002837f1f9c00141bd8d7e001a0ddc6b9000d069e35b800683431ad4003419b8d66001a0ccc6730005062e2ec80068313175c00341818ba6001a0bec5d1000d05ee2e6800682f3172c00341778b92001a0b2c5930005058e2c8800282c31634001415f8b0e001a0aec585000d056e2c08006829715f400341438af6001a09fc545000504f62a180028277150400141398a7e000a09bc0070a7a001209ac0070a760012099c0070a6e0012098c0070a6a0012095c0070a660012092c0030a620002091c0030a5e0002086c0030a5a000207fc0030a56000207cc0030a520002079c0030a4e0002070c5170011037e28a800881bb140400440db89fa002206cc4f9001103461ce800881930e6400440b784ea0012056c271000902ae1378004815309b400240a784d60012052c2690009028e133800481430994002409f8472000204ec2370001026e0b280048117058c002408182c2001203fc15f000901f60ad800480f304fc00040778272000203ac0ad000901ce055800480e302a4002406f814e0012036c0a5000901ae051800480d302840024067813a0012032c09b0009018e03e800080c301e4002405180ee0012027c0750009011e0388004806301bc002402f80da0012016c06b000900ae03480048053019c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16b658f874b17661d220b3c201082605340d6814702cd0416082810887f7273c1fd40af83ea02ba1ffc3ff1651169e3b88b208b471db4590459f8e8e2c7a2ccc745163d165e3a58b1e8b271dbc59045918db22c722c7c0010fe516361048a968b17281c5944589941e2ca22c3c005105916165028b288b0728345944519842a1462074c0e91631160630c8b188aff185c58c457d8f3a2c8a2bdc799164515e649e8b268aef24dc5934575927e2c9a1cbc99f072d08ee000823a8ae308144d8456d83e605022b5c1ef010503b60768b1881cb039458c40e781ce2c62075c0eb1631159e0f6803284ef001413b440188022ca2204c4091651101e2038b28880b10145944565841212520cbc197163906460c88b1c80f7000c03d418d831a2c720c9c193163906560ca8b1c8ac707cc33b41ff83fe2c820fec1fd164108ce00382328407080c59045618daa2c722afc6d7163915763688b1c8ab7085457f455192762c9a2a5c935164d15260048b028a8f1e7c59145458e862c7a081c103163504060808b1a8a8707bc2ca45418f422c8a291c797164510760048522856f105c20e8b3485472c7452e86d48097012c2ad8b1c84870adc1518cdd19be335466980fb0a820a8c66e80fb19be32fc6618cad0486324410e8c928a832c6408b8cbd198632b41218c91017a324a151c2a3197d14fe76384971d9114f63cc8b22831f063c58e428d851a0a4c0ef40bf818202fc0ef453b9636088c02c810087a335543878d56875f0ebc0ef406180c200bc1e84107820e2c6a29cc1ed106a15bc2a3426b8e0e09aa29bca770a6b291c5ea8a3e8a0b141461d42a38546331a211c4231f3d14ce2118f9c847308e463344f589ea31da143c283050e29f451f42d79ce60b5c73a45319b4e1dfc6d4452f9d8e252c764452d866e0dc41b0452b8e3a07040f38529800a0792293cde7046a3792292cdb51b6e369c6d48d9b16f6364a290ce73117639d228fc76b164114761ac8b5d06c5146e51d8aa681c72c640728b5b01c5145e0ab840689ab0e0c26a81e68a2b2adc5598b368a272b0412783e688070d7c5c28358856329f42548a3e854b251c4a18b368537092c20883ea84af093c26b83e684a711fc0b68452846b1f4c59142318d461bea116c14b02ba21da115c403165108960f6854682732c7c3a58bc10e8d03c634187428187238446e81e0801708ac2898225045a08fc6828231054a0a6c0058139046a094c6728ce704ae03c46498c9119aa334c6318c650186181458c40f198d631fc1588c9119a631cc0788b1a8563323463d8c8b194232d465f8cca85370a6c64d82b101f632c2152c2b101f60a9465a8ccd0016339a289cd231a5908ae6a08d3f0a2634bc1158d308a2708fc68082c5059a0ae66918d2a847f0ae428982a3199a08fc1528cb68a27338c1518cc7197d0a8e11f8cb31962095c121c22f192d08fe117829b193908be15185130a2a08fc1218505045d145611c8c688a2713d463c4505986e15cc61c45039be6001c6fa45019c5e001471844ff9c7a20dc71f439196363c041c88f0289fb3dc452f8f7289f73eec10a8fbc855b3f0c0048fc4854b0a6c65082ad09ea08d463e429b854a13ec11c829a89f713d463d423998c6319411c808f163113e65938e211032388a0fdc1fb164113de1d183b089eb31cc04c8c7489df334c66a866b0cca079a276ce6d1d023a0c7398e751cce2e2c72f43c796421a8c3e483c689d3079c0fa81e489b32aec55644d58ffe2202268c77b0ef20e0a265ca4717ae2902264c749163d131e4198a551489106e7a8841b1ea51316261878907c1130e3c687910705130617382e103c912fe56f89c5154912f64de89bf03c112e63698b1c896b0d0c02280e6895f1eac3d487af16322c7402480e6895b205c49f44a9908621240f044a5816a2c6a251c45b075a0f9a04dc4110826079203ecb2900fa026c20244a19ea2286c7a9449b828e0f621e2c413028e0fb201cc40916de100a01bc59f0c3100d647a83c4804f00dc01a8b19004e2c7459187b10fa61e7a013cb1b0062009401382670072042a24cc7b10f31125e4ab895103cd124e1f18aa4892324e4593448f9392271c0f0448d9ab635ba084c1091635122e40b8a830799122649f8bb71279120634e876a88fb1a7c502447b9f0608247c241a1964e205c56f81a088f32c6c238c223021511ae0858b1a820b2c6c5ab810488d30d745c683588133026458d445d9d2e3ab222bca7d1066290a22acf0f040a3c42225ca7d149510fe7d2843e888b1dcc590421384263eba21fc2131f5910f650a8a13166d0fee34f839c87eb2b6c5688b3687ab282c59443bd9652281c5f28a0a83a72b7c1fd41a187c624d201dcaeb07e900e601b803500762c6c04c8039077a2c7458c80030342185430587991645068652e8b1d16461ec459389a707be1b4c1fc81a103a60f5c40581e70b4a2c7a1decb1b013200d401b8b1d16462c640068b27077a07b452e83d4886f0c7c5c0832083a706040e9443594fa290a219c7090e1a2cda213c209084d10b67a884151ea5109e22a840d08ce1252211cf9909be3e6a1fec8af175e22b21fdc81712690fe643c8bd310ed0fde4a98b3684273ea41098faa87eb1a8c3b543e391de0f8a0f5c15903d60e7a1f9c16503c10fc659489c504e10f8e47681e087c3) (ReplayFast.packedGroup 6 0x1ab2358cda70f0a36a2004ca7900111abe52e8a408d5b1fe42c7458d882a1632355c2910516077a057c095015d1aa64548bcd1155115e52e84568d4f355438a8d568d4b383c1288e108d372b7c2798b2887033bc41c08ef28cd3103c33446938aea05ec2a5468f9b4e1e3c6d4467d8eee19f2323cb210ef2191a346c56303c11a1e0f0867b0ac51a062378b348cfb1df459b46799d7e3b52042c0850ad518de1c58b1a80bb017431b4677964e202c2ba81d7115d19d61c181e7101622ba339c37106b50a8e1518671977e12e2118ca77046114761c5851c8cdf205c53a88ae8cdb0cac0f24669881a2cd2333c77b03cd195e32b8b288cc30d7c5c3835a8cbf36146cd465b8cb62f342b48a7d1155197643d8bc910f9196e2b48a7d115119662d085428caf103423784068cab1dec2dc85928ca716742a1465196421a5c3bc85a6837b06f40cd85a68c9f116c129464d8f621e8a0bec54502fa132205cc0b90176077a325c07100da03aa324c1c7038a1892323c69b0b4d191653c85488c87293c52443af89ae0eba0cbcb1d03222da40cb42258a9a0892320c16f03bd18fe1d483a703bd18f653e8a3e8c77079c1c1880d115d18e626f84d7155512660b68499163908de11b8b18875f137c55343ad875a0eba120c241047518de01e80bb02d6159a31ac7af0f562c6405c83328c67071c0e281de8c63091411d462f82a215b2316c18d16e6063a315c1ad03620792314c4d7099900e601c8b288c4f00fc0ba85668c4b0a5414b81de8c4727044e181e08c432704408858e8c3f2c8c3d485468c3b2c8c2fd852281db2c640768b5301cd186e04680e88c333cbc7a142d19e463bdc16845cd9d9a3b822e5cea11d7917267508eb68b8f39e474745c584ea398a2e1ce4f1cc5140e7278e6889ff140c27f45c19b5a370a2decdad1b9116ee6c08d968b6f36046ce42c7858e35ba159c2b31a9916d669a8d4c8b630acc6a3452b9a6a351a293c5010b9a3b8a280c4f90b963b3a27cc4f90b923ae227cc4f90b8e3a8a27cc2cf0b8a3a42167c2c10a4e39ea160c2750a02399213ac4f904ea0b041678e1689f313e4728427589fa09d42e18dda89fb13ec2e08dc489f713a42de8dae89d312d42dd8d98896b12d42db8d82896b0b1c2da8d7085cf000440988af10b21fca163c2bd0b62357215ec2b3058e3522130c1ef00260c4c13042b3857a0acc69b4279803a006c58c80b5096900ce007800d03da016c13c803285c30b9c45e88c105c213a223dc715037214aa162c9b903e61a7c341867683d7026411a81ea845f08bc1624255845e330c12a84fd19b50af611782bd09f63312211c47b0845173e2e784228ba711ec2e946178b9e174a30acf4d1ec1184e7a78f5e8c1f3d347af460d9e563cf2305cf2b1e75181e77682e48c073b1476d46019d863b6a2fecec51db117de7618ed88beb3a5c75745f39cde3a122f8ce711d0917be7378e868bc739c474345e18596396a132cdcf04c9177e6e882648bbb36946dc45db9b4636e22eccda51b75175e6bb8d8c8017002c6b442cd8016359a162ccc3057908be162822f19310b1664a8cae855b3ecc15642b99f663eda11fc23f1aa109ce11f8d4e801708fc0058d52848709cc69c423f8bae0ae416682c5048608fc68145d784e634f22eac2731a750ab67da82ac84273e9c10944239f2e108a2e9cf95084514ce7c985328ba33e44299447b9ede11ea2e7cf6d08f514167b5850489eb3da428244559eca13d2172ceff05c90b8e77e82e287233bec22a83911e11115622a8f168b9b3b2c2e5ceb50b933a7c2e3ce8d0b8b39dc293ce610a0313e472642cb9c3e0b2a164ce1d05910b0e70c82c289ff385416044f9859e13fc2808e1309f23892280c5011c6513fe27f8e4084cb378c13242b59bc20ad2150cddd0541140e6ec8274859f170c16785031bae149c6f445038a0637da2e1cdc10b8336ac2decd950b7735fc2dbcd6d0b6b35642d8cd45058f0acc69942bd99b20952159c4fd0b620b1c15e8cfb19ae0aca2d8cd231a4913f666084fb992a32aa11ccc2904710be66138238855b0be415684fb1f810ab61568fc885f30be427e84fb1f7d13f61568fc688f711ec7c084fd1ef111ee23d8f8a8a0b14147bf84fd1eed141623d8f8889eb13d47be84fd1ee913d623d8f8685cb0b941c88f0c85cb115478d42e385c60e4478542e388aa3c62168c2d107223c1a168c4551e290b2e16582d109f238b2168c5011c750b2e27f8e4885930b2416584f91c550b2e2808e38859313fc72342c385860b2427c8e288593140471b42c389fe3912160c2c1058613e471342c38a0238d2160c4ff1c85099613282c10a4e37c2160c5031bfd0ad617282b50a4e37ba15ac5031bf90a8617182a10a4e37b2150c5031bf509d616882750a4e37aa13ac5031bf109ce13982cb048633fc16142739a4634a212ac25505920b0415a8cfc84ab348c6934239854213d411c827504aa09cc28245af934e2c9a2cdc0011082204c3f9459583de166c2ca4215842a2bfa289ca5d077d126e55d8ac1049e0fba0a0c1f3075205140a0408383de02c404b8082892b2aec289446d8826126a004c009160500de58c85e5006d105e56f8b2915c62b941cd8b2084d309a458e43459576270455342d983e60d12104c46d0412105c16c849482172c6c027802d0215))) (q (ReplayFast.packedGroup 6 0x2ca4275851684c30034130442180b2201220dcf511ea6106c210478388621e0a004c9a3001116d62ea85b48c37186c58c484396360254083482d83e6077a415cabd155520a65718aaa904b16ac41248278aa621fa412c8031592244a244c489164d208e77482e29043274c1cc481f848e2a9240ec461081a0fba378c8d7157a1bc240dcb2711ae2b8c2a8480d91ae2032407cac70ab520361238796901319ec3bc85968f2f2af43cb47cb87660ed40ef45a18b421f2a10ec38b06c902f605e821d1631201e58d8107169a04221c0c3810c152016059816b0dfd12862508b2890030af43a8848d036a350a3fecb1b020e2d3c23547f79da21fce3a78ee50721047608e8b1a8cef1c2c33b47f19d8e0cbc76447ef99aa334c08e8b1a8fdb39cc5c58e748b9b173416847eb96461fa63e485468fcf17ec2fc848e8fcb272451f4377902e0dda3f1cb230a462eec2a347e18b262f0c2d147df9652104c0a786ba8fbb16fc329426f94ea09ba39dc73b1631196619c8658825319a4094812f01351f6e05681e48faf2c846c885310fab366c6d8472b963a155c39547d3848e21342c740af868602ba3e7c3ff014e101a01dc03b16410e7e59085bf073d1f2e47585bf0a851b2e59181e10bf2148a15bc113022a0adc1a145259b6e14946c88d9a8d631b2c35881e68843108459a476f9b4e1d046d4468b87121dba0a4c1490d162c723e3c0b10166077a3c1c415085e2ca40f28a290f051eee76a8f5b1dd23d2417187b98e9a3cda3dbc7ad14c6156a3dac1550d751ebe5948477080d1e862fd85f903c11e7e126878e8397072c1fe479d82022d6c081479b8132152a3c6cb230bf61e323ccc9990a951e5e5718aae8f1f0c8c5a9831c8f1b1e34591405580aa041211bc7ab0b561602047c08f046d1e1658e845f0f091dc63b88b228f1b1ea42bd4789957a2aba3c3cae1155d1e16024818e8f07000c0f3478181320f1a3bec8150b1d1dae4cc848a8bff17b42ff876b0ef907fe590820316ae07fa3becb19008a0df4075477796461ea429e477394ba292a138ca8304e112b64cc84ac87e70fcc59147718f9218723b7cadf155d1db6027803103251dae2f686b316310fce3e4861e83932c643d487af163a010c07341918f521ebc0c8406784ce019c080413f827e07241f947698a4239f23b3cb1b020e041404a805501351d7e34d8b2711d22aaa0e0cae1154901ae072806b01cd06e66aa8d57037207040f2475d849e0e3203fc18f00fe06423adc113022a2cd2344cb1d0d12295c2ae47139e82183c30b82131e923d6c27a85d1087e1c4a3acc3370ce51b1605a8b19043a1502303c985131e2cda2e7c2510e22163a2d8ca71116e1aa22accb230bda14f2163c2631a862c643628ca90b62123438782c685f30be42e743818702181a168c55907020b4222ac2f908a90e461c083908bab098c2ea44ff8d4a13fa13ac2630d4a08e413a8e6885871a9416144fb84c608e427d8dc885931a9416445e18d4a1782139c26304e5090e1318242856708e413182b2847f098c11f42c184c61a9411c82c08b8b08e413186a50b8913a6131823909d113e611c86a504c613e2167c23904c61a941678e8e8eaf08e413185b089fb098c11c84fc8ea708e413184fb1b851d461318239058d0af61318239057903ee131823901f512d61318239096a36722ebc00b0bad185e17c861688470be421145d385f2174a282c2f90a0913d617c84f48c1b1564306460b8ab2182a171c38105c50b961c08eef05c91d3e2ac8f268e9b1564794474b8bca17a40f044f1931e156a113c4f108e60e3c113850f08391d262f285e9048d1d1e0f2809b049a0fa2023c18f008e065234dc69b164d1d161d18b288e8714946bd8d848e831e4c3c781e68e7f11447b1473b81d62d240744739963602d4083473581520792399c281050a077a398cae315491cbe2dc84908e5b0dc421b472b8f721572393c23904c60af41e8848c8e4b26644b8472385ae399c7258e528e43084c2e8843f0e251c46417883503c10b362d7899908d1002e13182cd0e42350c38d871100151c86139800a8e3706d469745599e3a275478f426399ee33e42ac8263163d15660a48b1c85f329f47bd423984721b1458c855905f10e067798ef107021c5e4c88b188e273ee41564711848608fa387c3d11a61121e243847714851c3657089c5155d1c26243847714911c1e3fa88090b1d1c1666a811719a5073e0e785828e070dc41b246d382c204ec0f042a3963a1c2c15146558caa2c820ebc05b0dfd072e0eb81cb0ae9097e11d86d304be1c0653e88a48dff00f42b346f195c62aaa375c47708a51b7e52e8a4a8db3205c50846d78f6e1efc1f046d594b20852348c2450da51a1e0f086910d0d069e2a281a70b3d1b4e12e823a8da302dc19781e4839f073c2c244cd89d61332049cb1d0e0e1a141348ba90b210216049808480132b7400446778e0e079a0bdc54b0cee15d40bd81e68d9f3d6c7ae842d1e7e3d12366cf451ead1b2e6d387831b51095626e8518845f19a401c40fb845e03ec12a46c585f2012c11c46c39ca6399a0dacd55036a355a360cb1d03ca18ac02181968d7f29f433a865b9172196a343c2470d0d1af634d84eb15551aee594822b1706101a35ccf331e891ade6aa871d1aad1ad66be8d848d67044458d46ad93a2) (q (ReplayFast.packedGroup 6 0x171a4afc7f90ef91e763ce8b1a92bb2af4553495b9186292a4accda7045a36a24a9c7d10a9125360a4855c8ee720cc3b9494b8292157a34ec69d0ac524861f783eb09be2482397cb2712921cba4a3cad5166d25162fb8380923f350c48f437382960dca078c5ab159203c232ec65d1651010640b8040923f1d5c48f43598bda0d622eec60f0f7217724a1c5050e41250611681e4927f29544198a4a923f1234387874c8e3b234c48f45dd9e923ccc7ad8f450bba1c8238ac7150e3a079a49ecda71b61197657581c889ab19742a984d4925728f45534027804e24aa49dc5c50b8d089641e8224921b0104594490b917a079a47cc81715d6123c42545d18ba210fa267c4cf09a62cd2467c81107f920066b588f88e9b35ac46788008473242c6b588cf04710b2e48588cf1ad60b2a389c90d0e250b1e4678d6b058d1c9e6b588cf0e4d171e48585c684eb35ac467874d04e913ee4678d6b09f517d648585f488bb242c22e42b3919e0aca2e2c8cf1ad61712274c8cf1ad613a227cc90b1ad6233c3a684f88eaf233c3ab44fd919e35ac27e4753919e35ac3a94751919e35ac3a842bd919e0af207dc8cf01f512366b5848c896b35ac46784b48baf35ac2eb400b9ad6002c6bb8d8e84272434109443f921a10fa49cc90b1d2524de6b58d74926b35ac6b9492d92163a52225ca55137620cc225491f908a247a493c3830d5104e609c8926898b15cc3544393898a0e4c1f0492b809a159a1accb1b07160d621b1c35b16c20d8a333c7790ccd040e04a8102925305142b6404195d6212a019c041018200ca493c59f0b5a137c37e49258082225a490c1490a89087e10f81191085247e4bd85ed0e490b3e2f687a2858335ac48588cf0582171c3f682ce8e4324342e98720800f001c59a45bd8b7a0a820c7cb1d0092063a48dcabb154d063e58e814508ca063a48cca5513762902488caab17c221b23edc07300a21f6a487c8df10551fb63f68e5e921b2c9c4868b291f422bb47d1490d9f4213cc7d1490b9d120bbc74545259b421492484c9c5155921fe52e8a46875f135c26f83af17ca2aaa31bc0bd0c6e11a2116c77f041e2c820aec22d02ba2f5443f462f828a18ba3a1cb211b26367c3a1490781f215bc46d4905809e0792481c37511c124063dc8f4891f70df447d464182e219022e0c5c109fd23fe12784d707dd23f60a283d891f7011415443e5849e0f9247cc8cf07a22c740dc87ef100123de6d3820d1b5123d61078d7b1b5236143ea48f1963202341be873a91d70d845c4835e91cb0e2c05a835c91c30e2c05a836091bb233c58d8cbf0e0a0af246dc4a90d51234641288e906da0d82460c8c1119f324405e8c92919b361c6cd888491931d3c73548c78fa22cda462c371016a0d7a461c83b107e0782460c0fb197d0b8617083fc917f05cc0ba8356844b15bc11248a783ca09341d848a39632044444a45eb80a22252112c5eb04491a9659187ab0a7914061508db11b8d095e1d282568723051c20983e484c705141f3406f863601bc191415582aa050211cc74d0722098c35282390a023b9a150c74d05410b2e3a682ca89ff1d3427f42b58e9a0ad22efc74d0bbd09963a6826485831d3416045c58e9a1712167c74d059d228626b83a507dd227e58e889d03be05143b6489d83be051431f889b81360f622a1c08f0a8522664e28a751491225e06080590acd225658c804301d9102e0ab840a8733237c1cc489391d22a9235acdb50a4a14c435a4891870613542aa865c911f297c4f089d507cd1d063a08b1e911b2c843e481e10d3a1112394cd550e52355a444c68f163d221e73988c11ce922166d98d7b0b75211e423856f1149220e2c88ba90abd1bf61f3814982922c7a108c5690e161bf2101c2110405020604083ee8b6702543fe45958b66165243dc21b0a8d21e63d287c50a8d21de5278a6d149521d679986cc90e31a842b1486f965212141cd486d904a2a92435c4df09ae2ab23a6cdd50436374a11fc74d047e21a46a5423f847e358a434cd551aae2ddc6a148658bd20892430cb1f157a16ac0a487ab0a89217e288885d85d619ca42dc7c91645127626f849d1559029605080a50641215e05b80ab064108ee12c823a8d132c743d4868887372ca4275839a83af05c40eb485596320df402480e284c31f1c13041af836606bc59a4577964e152c5ec857690a734c42da8b1d1abe35840da8d430a55030e3fc80c30b1d21467688ed30a5e3acc2e4484f94fa292a1fbc94d07ed21364088b2690332064593484b96521a8c53b85849093205c593482591e22c9a2eecf570a0917662ee85d91b4e36a46cf8d9316f636423e0c97711be25c2306c0bd0af5182e73988cf1ce90b96172860c85870b9430542a185420b0a139c2731ac51d3611f8d648c1b1d3430645278e9a3ce2168c3911d9a3b9a165c2d10d4a08e4131852685930b2435282cb1cb91ef61648e588e9f0b2472b439187221d3a171ceeb05c513ce5938aef09e62c8210dc7bd163e1f0410d8b188f7b2c743de8b1e8cb3043432c40af804202ba404ca77138a1b7a348c28b05d21a423cbc98910491d7e4048b1e84df235c3cb41c984de2ca207ec7ab039103d6275875e804b03f401280f501d9075e05981d68d5b0e9c348462790761ab2265c45914be132a310c8ed0c410a261448626900b) (ReplayFast.packedGroup 6 0x1c2c2b04ac384b60792560c6850ccd2afe0fa809a82432af445e41039636040c0904ab98f62156a55ac3590af52a7e59481570f5d156e3a5857a8aa3261c2ad42a5854a15422adcab50ab516862fc85a094ff1c8428286cd96523d0421686cc82eb05d453f4a939642088c5494a9b8e3626c254cc7c30a8d2a5e0a687ae952b05340d5451d851e1472097c12f00f52a4e59084eb03f7055c0fd440b89d6102a548c7a90af52a3e6c287d513012a362da83d113612a1e1c4877c8b672c6c08785b2950b2ca40a684130d7529fe0b981de935b235c59340db9af6361406d8b1e818720cc46b89ad01fe20444e880c2917b2aac5f28aa6910f2c6c08788428d631eac2f6857a8bdf397c2f985ef1ce639d44438e6b117a1d3c3588a7b9b620ad253cc16703c929ce4ea8a3e854f16245e383d4853b0a74153835a942b274c50a4a298e9e28a211bcb190bd208da090c12103c929c6024837501cd29be570890894cb2c6465488dc94c73a042fa4a578b8214c458f4a5392da148a0bcc51f02f2169a0dece5f0a4225820bcc179037929363e4821b0a8d0dae1b5838506bd28861b586688faf36143eb4a018c7a1eac3a48a0092830cdc51047d98f920b3a2c1c99b15d21f642a441cf8e961a920dec583039e06f40f342ad8f5a151a109c213055922ae41e8a42892315445e68490859f1eac1674779963e1de433d85988d2f1a5c58f4651870622aa2decb210f921942150c5bd12820a82524c56f10c9291640b8b2694733b44171421d816a0872519c7bd1cd5020e0e38082915715a445546978b561eac0d3465196421a5c3bc865094630e0c33a85690d5111165db84448ccf199c2d640db8b6e2332068c0d101b524f659187ab0ab1150659187c90a811ade35b893c945f085c0764651888a2edc328454d8fae260211bcb191312153411b472f979a1cba078cb1f0f5603c2516c0fb197d28ae07d852a945339ac513ce811269289675885c894470bac510c36d06c52876024837501c9286e725897894331d6c39d49e19022189a4d6c7a112ed25e62818521135524b60f987a091eb1d24352488596420a140ef834d838e0d32322cae90c8920e610b8668869b2c84111834c8d6f364c59086b711ea22123e9c9ad1aa90986009801504c1030e41c812501851a5607f81230fa5177e4e486948593177c164426584ca0b222f0c5df0bc10ae613285e08427084c15c45f5925a17d249bc92d1d5524d64968ea884e709cc49b423f847e24da15acdcd0569241e6b0893486b302f41ac457d8afa2c8a471c9e116451a4653a89788c6f17b431b40f381e6241a32cc0f30cb102be00f80ae8b9f048c09285ce8c5f0e8c0b6845b0dd5134e1da862e82bb141c269414b829605721d3c3a70d21189e47186269097010c08881b100a601ea27fc84b09fd10ae3d283e0885310a42158342846315bc3e48230942f0bac462497792ee1c9250ac8c3148500ee59085bf0f9200ea02acb1b02220152509c09703bd283e17583710cc128367588ebe924b086c2bd4285850a2492505c1c5038e1cca504c16b02d2077a3a9c75309fd281e13d837512062e44472492582d624924d3c9a71ea1040e58d811d020528164228a3e940736f44c049fd85ee27f2500c7c90f45254e573895293fb0d5c3e5862e8083010459449fb8f92148a4f4cdb10b79087e10f8b1a919b27a446643f18d3e0fc24fcceb11d7513ee175826c854313ec1504237846e2c623dfc98914b21efa3cbc3510f2d27de24685b6909735ec3a947bf8f7e203a21fc4f5087d20565948aeb102a271c42549f58f423b721e4cb1d07920f3c0cac1951692064a429c853126924e673f893893e708d42a349f18f921f8a4f7c24712b9133e33484ce93db27541d2895c93d325046d840df81be036e06d8b3493cf0db41b044f194b21efc27849b98bee3afc4dc44cf899e146247ac48d000a23d40dc453399aa0484669443f884611541098533057210fc156451987de2da41f444d388c6134c1bc82190a312796024846506ea1ccc15449e38f561d2c2bd49e18f56150237dc48f0a691b5e0f0813d0df50e4e58f83930dae167a4efc3e1115125062988d92841b369c6d4820d128118be0b4862e93bb088c08046b79b2636c444286b70edd276e6c98d31163a36c4442868f09de1d32217c42f07dd27666d38da90ede083c106852893af149c7a44801828a077a353cca71a621a9c24680051001242e7398e75110e242a35bc6b709190dce1b985808ed31da449c49cb9cce26aa4e0c0b5163526fe05e8522825b04b409449bd848e14d24dcced50702208c3dc8712936f372c15a457d8f5615f24d8cd5f126926be5218bdf147d1a9e6538b191a622c74246874d0d4e13ba4d6c47b1aad26ae73e8938935314ac24642d385a609da26ac98909a9269e2188f52934b12346c348cb891a16ea305ce731cea182c4658b36934311544cfc533087d267672a8e66932f39f449c8ea493230fd4557498d9646262e3e487e293073aec3fb49819b8e0a824bdc48d1b0e366a06ec0dd166913f627e84fe886310bc21881e4898f26cc26344d587061352144c05901660a224bcc9c50ee525ce3d2859e8d2b19ec34a85628c5f071431744c389860e4a2e3c7a9163d17162e282c10b8e0b5e16b8e4a92cb271456f878892c7051c1a149618b86)))) (q (q (ReplayFast.packedGroup 6 0x2b2074c18f147a271412389bb165207b42b7824f04be2c7c07487a906fe12bc044808d113d03a6591853d016a0db47b18a37138a091c4dd8749165204ec13c824f027e03a442a8113122a0f7a0c7c5af025904fe047808d01362482096cb1f0f8a1f4453e8aad156e1254559814907c220cc07988a90dd21a32094c8bb055102b60fa889a80ff1f8c2a3836d043609e47b18283016a0d8c591844f0872111c1278b1f0c3e0dfc58e833100fe063c04489e5028e02b40518241025901fe58c8b1d009201fa039c073017a216c2914073964601cc10d87c90a8d01ce2258073163227c459140ef93162c8a039cf63162e116c09f892f103223a446b88ef17b6209447683710e6a23ac0398819102e202c58d8f630892116c594846d08860e3c07783f3163d03be58f8b2301de3d8c2268255051e20dc1b8845b08220adc094814507a60f3c5954129808e07940fa861b1492196c59240ef880a10240ac81f70f92147a039c35b10be111c220863101de3d8c22d8b1f103218c41b88073025205141e983cf162a077c0138b1a82530fcc0234073861e04a4039808d16460dc44c5873a861f10dc046812881df0f640a48145061e010c077808903be07b41f182470d3903be07786b2861f3d8c22d83d9028e05145918371025a2cc459183711ec6116c05483ef09be0c3c5378857081205640fb87c90a3d2cc60f2808d00e6262c39d4b2f861a0c3c1f7412d886e022404681df03ca07b43cf824710d504a604d88171651049e094812d024e026a596c8950c36026a595cb150c492c9634381e6962f2c741f98b1e922b052439f472b8cfe1caa2c3c9150b0d1d1e58d838b00be019a0c3cf63147628f458b8246830b061c0c280e48e7f0e8c33483d88e6b3d8c227873f0ce51b1e1b88089162a1cec18f80730e6910ee7b1843b087219ca1f4cb1d02da0e8c22d83d9032a1044573413f964623bc47683e911d22f6c4128f6313e21f2458c85230a8e0dc44e088eb0b5e04fc41288e9164627c458c8f63051e2c4458d413f94fa04fc53e821b163227041b88f6313a61a740a48b1b1066292c52f86c7163a228c22583a310d611b43c28746827f078409f8b17827a22923c2c10f0c350cc67b18331089e1e12493ca7d124d215e42b80a508092c561b88089063508f611e823a90fb2e9c43e486582920f6241fc83f10c924362b78a7d07990fa659489c5121908ce12283e88233088408c823296132c2459447e794ea1f9c5024acf959e290a589c0bd0bda0d82588c37111c12c3e474882917c21cc2554cabb15512c361ee8b26810702240414b0b964e266456f881711d21a4a584c25b10dd2c1e76086030702183c30b82130ba213d47ad8f490f72208c582c9f91dad2c0e52a8a40960326c41e888529353350c58e8d2f07a226a257fc46708e61d6a4e4c46b04ce2c9c04c85af15c623a42a5447d939229dc23e47b5929e255459b4527965213ac3da41039e82149c7a481028a3b0d0c15b851c8d372ca434d81e495fb079412583b095f72c64022811101cd2be625a898095ef091c52e884e95eb2c9c4cc848895e7023c2a24a979652079404d8a968f371e6c23543db93320f6a578ced30fe52ba611185b2895b12b4593420782ae088c103407f963201fc5744aef8ae622922cdc5fb0bf2166a574c34301d9166e1c481e1006a166a573cb19035a18ac1a18ae5811a1cea031c06303bd1ece14687b295c3116c1314adb9576188c5574ad781121cea517cb19016600f459a875b145d0e5e3e6839695ab08ac0ac868c95a31a7c346437f84361ea43d58855163908b611680ae84ab0dfc12a4acf97c6290235acd850e86368435a4acd9332211440b88a4956b086c2bd405b9636077c05f805b00cd23361a1873a896b23042ea8d4b1362361c25a88cd163d29fe7ad872189ea1c8210ec3710439209e45c8826854313a415047539b261d4a4eecb1b012e27720cac195163927ce1c78385035d225e0ef8625112d26b6126862a92ef2c6c65f87050ead1c5e72581bc86f70dec38b41b983720f4458e494b81320402482c19700fe241245fc8e9097d226656f889284ab118c12a484185d621b23f5c83314be116c44c47b1851e18da3d7c8410f41040e7a08f351e8a3d7453f40cd851e033458f810313aa257446b8b268207033458f8103135a0482081cb1f0f52040c2bd469b8136147612d840882072c7c3d4851d163216ac34d8b1b071602f40668b1f08fe040c593469b963226242b6c5570afd040e58d805f16522af446b882910562c8427981570446041454287cf0205147605e8b29163e1ea4066847f0a3a2c840ab8b2711ae20ac34d8417150a1f3c3d788191636017c11183430b66041423c809b158e16bc04c800307ae0d4452e82688a3b033458f8abd135a20a45934359906225da17bc55709710bd6288851c819b033417a8b190f6217b42bd408181020f9a17ac2eb0a222c6c05a838b0e05033628888bf08fe0eac288835908a6297c3278b1b00be1474472838b016a0bdc17a8b1f0f52159c066849903be151c3f58b2102a20714372894b0ad922fe58c87b1156a0baa2b3cb1b00be27cc13343598a222c6c45f83590a3a2c6224cc0b30acd0d6645f835909312b2e0ab8b20883b11742fb422984521072563c16d0c5606aa3d9c1d703bd15463d985508ac3) (q (ReplayFast.packedGroup 6 0x1f5a1f5c14507520faa468c9bb11a123c658c810f11e112462488b26925f14fc00180d68ab7156c5914929963e2af42d5859e923f2c9c1a8880b11a62bd248bc24d0822248248ac623123523d632a83828f2f0e2444c433986721e5a479c297004d235631188d195761252461c38307f915ae25e893e81230dc439a4087810e02442b548b188da03a244dc4df09ae20a2210c2970841225e11e873480f706c402981110086018403d45658bd21794311428d870a0d9c4754253851a094a051c0a30ac921c60ef83ad1251169e59086a110e21cdc2d344a3848a128a440cb2909d60e943ef487d938a29d451f4879938a29d451f486595be2a9242dc7f31093289476948398ade122a40dc511051e1db2404c2350a451ff626d875a8e5f2c9c2dc894915c6235c397881a89b326ec26c47e1874a03a60f2809b01d11dce12386ae8edb0bac10e475d8446017c0d5475188b611b239acb1906862b940f2472b90fa22020d6cb1d028e06b40ca472787c612fa363c16d0dd5042e460810a8d671c9c3a68b1c89e713cc5948aed164d1ac63828b1a84e709cc6aa823f048634c46978b751aad0cc6209833084bf1bdc12f46958d8e2c62344c83315ed0a861508b1e81f303e4568466d949a2c8a333c38b0b5e21241e6405b80b62c6a25ac751096905d60ba88968ca31d4457c464f95722c8a321c1310ca118b60918a868c37199c58f41cf839e2c8a094c9990251181e5748b1a86b3234c1ac45cd94e22c622c3c6b11645157650e8b18855b0ab4591455191ea2c8a2a7ca8112a5147e4fd8b2289e3262c59144ed91aa257a252c8d712c912565568bdb154d0bce3f08b2081070bcc041425584320952222cb21088a169a149c23512950a46533855080bb0a4402e41d78526075a249cab709e111f6479869481af035c763445181fe049456f84928893007400c81b88877008c00f81b88813219c72543e589be12545ca83e4813f29a4321409d813a027c1ff43f98a2a26421e9c51515550f3e43c8b22872b14dc594433b9376246a171c62d16390a8e1718ed11da614bc74e85c8837b137c18d418d95222c8a08ec2010a7d042e48f89a882070cec2ba406780ce2c7a03fc25107f101ce53e877280cf019c03f8b1d00e6187a03fcb1d16461ea405e853c80e7019c6978243047e002c58e83d100fe297447688ef1c9601cc6c988e91dba235c74e88251ec604740f088c30a9e0a8c5918dbd0f522024344810b163632fc516809309722ca47a08f2d163232a43828a8d0a7e1b94371842d06e20b1c6c587431a861b7c47585d90bc226dc27f8af915460e2c3a78e5512f206f47c68eb11cbe39ac2768ea50b9617242f189351d823b5c76885cd08ba17f441182c30fe6183c081411d963a29744e9867f073a1b742af87a91645042e0e78b2281c31054432406791da23bc0398b2111d22f6c4128f6314fa20cc1e780f913a62c6c1f88227163e1a1c07080670fc5038658c8371164602d421d88eb0252112c0fb838b070a28c40fa886b074611b419888a707b2228c088814904361cec3468547011e1ba41ca86a880cf2c8c58f8067017a1a92033c3cf07e23d8c47688ef13a629f449f83a31066292c52f80f915ee01cc59081f316362c7c1e982350d0e019c14784510c4a1aa404b85730dd211ac08085630b5e052451883d90eda2afa033c7c503ee0f3c1f88f6314fa274c47688ef1066292c52f893f074611b45ed882511d201cc59080f916362c7c435887715ee0f4c11a8687044e102404b8067046a00ac085838b070a1aa42b986e908d6158c08f803102921cfc0c6850901c20d8a033c8a703ea021c2b581c7155a2acc28a8607132a28c41c587fd00ce04742b98571122e22c2204c3cf07e23d8c53e89d311da23bc4198a4b14be24fc1d1846d17b6209407c81f3163621ac11a840902921a3437486a90d5a016c32081df004e229a204c3cf07e23d8c47688ef13a629f449f83a317b603e40f98b1b163e21ac4198a4b14be1a1c1ec83e7082a0944122864103be009c04d81f500b6196c51881e7179a161a02dc38b00b50fc653e83f116510f7e7ab8f8d12850f4e45988b9079e03e447688ef0d0e079c1e987d116450f4e2d283d3116a22dc28a87c516450f4e27884c30b3e1eac59143cf91da23bc0398b2111d220940f08b1b0ade3d8c591883f08962c641b88129016a10ec475838b070a0e3c486848b10322ca41d1846d06620d6c22184410ce50d6e594840916e21012198cb1908220d0c596821910710c3e312885e84bf1f1437a89de83ef1f44004418f851e2c420c3c3ab0c9d04ee58e8a5d0e550196036806503f904b603a806903f904a62d784a511d503a6126851881af3b243f8866c80ff01fc58d40ad88fa2ca203fc8e91ec60a0c1b68bdb104a23b41b18511088e10e4591807f16322c7c3d587e30c1a15ec46887490e9616bc1c58aad0eba2adc24a808f0292165c2b188330fa229f437484c3115101fe4748f630506209446b88ef17b623b405a88d1070a16bc7b18283162202d41b683631646113c21c84470a221424287807f01d229f47b18b230872111c288828306da086c29e80ad01ae04b412380f3049e04a2056c24f14fa3d8c141836d0636137c5568909146e091c4dd8187165204ec079880b0252086c5a48045163a12e42ae86770292) (ReplayFast.packedGroup 6 0x13658d81e50686013408245f18a2204822f1ca3d0731171e09283e30c59170e58e86770f52024c0f38555074212e40a48a5f07cd166674e85cb109102e658c80b915ad15fe3d28a048287050c4524553906228c20a5c553029615fa2c8c247073101460178051020915f658f85990a8a1eb4261426d8026003419b826c8a8326ac49c87ed0b8514ee59186370f5615ea295cb2904ba21ba268c123021a2c8c3d08942898f2624413449795be2aa2194c32900061b42246cb1d0292171c2c8440b8f861ed2194c497164d0c961948325035d0f56141851108a50d861cc8be5121d0d5e594814f082608aa190c24f08b20e8c04083b105aa23ea167c0bd0a450b1e5348a4f14950ac641b896b06c10a2e09b874080e32c6c421809500e1096646b882a84631ee4482407580ea01b419041e386ea09ec47241cd9a860f4454641b38d6a26da0d5c4f309562a920d2c67d14fe19120d1c46708e62cd2085c10b0b75067653b8a4a823b047406b4179902e2a0c423416b93e23b1a06dcb27102e1e6206acb2904b610441ad40a18bc617c43f68e6a80231aac3b6400f963634c458e8cbf01f6214c06d8b23001e00440da848d14ca17b43528b1e80f335ec35a4011997e03ec42980db001e2c8c6a1816b0f9234c429586a70e0a01e4163400f997e03ec42980db014234c40d18d31014232fc07d88531646036c58e81b5091a2ca40088a6501aa003c653874d19aa334c3358533163e1fbc0ce87c90d4605e20d1cd4302d614ac3538b1f197e036c38282c716461f24594823111c6179447c8b2682f3299459488e30bd21794247865d164d03565918b291506127c28887e3131a1bb458f8a8f12b21a945228da71b5222242f485e50f26123c1588a4707aa0b142b18a5f02921e0c1f6400f997e03ec42980db0142003c6988b1d036a12345328a1716522a0c59185af164e205c0bc87c90d462bac40a80ad034620dc45789650b7e03543ba41a3816a21720bccb270b5e2a3c6d38da911122c7c3c9817481ab134458f400f963e32fc07d88531646036c02f838b1a622c740da848d14ca02843d581790716003c05a805d14060d5c145836101aa159a0bccca70e9a335466987ef0a6619ac0ce87c90d8a068c5918b290d461f243d58a770a8217a42f2848f02f22bac59341a383c607a4080419d964226a4547416b963e34c458e88530a562a3c23d848c814306945908dbd13022c8c6bd8b1f1b26067405080111a622c74516885301b62a3c6c28da711ee11ec4ac87d51b360734246852b1a8605ac0d18a0314fa32fc53287ab0356183465384790202102c12c8342835734c435989db0a6614a20d2c0a11a622c740d28b19194e230442980db16461f246de8981197e1a9c359852b19aa1fbc2998d4302d62c7c50187ab11c600043a586050ebe13bc00281e502ce07543eb41a9918214aa0d2c1a51952230442980db163a1c14698874d197d069658f8b230f921eac2a3419d997e03ec42980db1a6202840d28d430a56123458e8b1f08f62a3c3538705058e0674591419f85d62442050c8c110a62c8c06d8d310142350c295848d163e32fc3538705058e2c7423d8a8f033b1eac3e48546801f003c00b8a028143214c0508dbd0fae26020bac833146103de41986748143214c06d8d31059e32fc29d8853059e36f44c08d7b1b0a1f541118b1d14fa004405a819d014206a423580cf01a6067c0cb40a1844636f44c08d7b1b0a1f541d980b50b5e102c40c857d070a0e3c1118157038a071c275810f022603dc06781ab036618ac12c80a10f9e05d4263815d099d15f623c8573079906760808107033a034c06781968a77329c3598b23163e33543f7853319a619ac4d48a8f0f921eac2a3440b844602d420585730352199c1cd440b88d60444087809b08150ece02f838b0f390b3e42980db163a06d42468d31163232a446e41d18bda15f203cc2cf163d004600883a51651004658f8a77197e03ec42980db16360ecc00880791a622c740e883a513aa010459341d196422a3c6d38da90d1e11ec0e88793091a14ac6a180bf106614ec2d7838b14622c9a547cd931af636f454746b78d6e26021d9c3b3140628b44294a918d4a2c7a501ca030c661f5a546cd4b13612a1e6de89b68fab07a40e88d931b4e1f5206dc0db1b7a2602540c9b5113129fe3e6867c92231aac58844b189e62094258891094e30084011801d09ae1f82510c9c50a6d0de61bc8a2094df03f4579873a949b29f44228a42944b2664408854a943b367c6da42f794ba0bda4e5c83d16051c7e72f852113951c666aa8d570e321c7c59b4a058f861e8a193c057036206aa003cec71d920c9c00387b48287050c45749fb908a18f24a9c9d51132254a4f8c7b51d91277e53a8a04893b13cc24e49a991ee14a43b7499195662b4c555427f931209fa4c5c4df09ae125220fc38910c9106640c835a856f0adc20c841f0eb525960f08711149111ee6ab8d551b4e36a44ac879308f510c626b8431085e0f640a381e4885f0934217495f91322ca24a9c3a3165124167a4861314fd10365948467081a0d6a44acb19163a006400e8043120a22524a5c46d11622526010873492871f24291462985d618a2276c9c709d9162e5948aeb102e162a038c07103f924fe1c7875a854f0a9c594442988521d6a3ebcb1f1af6))) (q (ReplayFast.packedGroup 6 0xb340dd86931422170c20a8518824b03fc09283e3164d19763c38b2684e309c458c8b23001a1a9458f42719636144413885af142e266459342719646003432e8523139a1ba41388b268cbb2a0c40983cc8b3319742cc4401965210045cc84048477077c19b823a8c431fec310445f9b7a26da1eac45f07a91cc647687308f5f298c05885f48f4f12d40e68d308ddb140c4bc87251d4a1bb23a0cd430e811bb67a08b0688e3289c39280b18fda399a02acb1b0716015204bcb1b012e017c1a180b108e1168e4d2870f0b69164e2c986ed0b451e76123863c8c9f0434091864e896b12d44d8890710d206a2097c62b025e07923cdc3c515f91e666bd8b1f0a021b142988d9311951a062418680864b0c9431547918cfe16b23c3c99902f51e16006853c8f0717040dc88ca8efb26c438d80fa8eeb0f8c432475f92ea25c21fac51507ea2ab22ddc8cb0e3616ea3a9cb2908ea0d6a3a7cb210c662a4a3a6c6a70e85154e4cc855285a7092c1694701908a1c0207dc0fb1362241c4348a2a8e83171c6a58907039a34c451545d78b6a26941e88d308367175c0d946638baa1a9c2ec85850cc51cde2ea86a70bb21d0c331472994de2c7a1f4c3e91631147628e8b288567171c15947259d0624d237bce83126d17d674185f48dcb3a0449b40a18f7a028236dc7bd1cd91b463a780a08d8f1d3c73642b59b660ad2362cdb3130109ce1398d888d6709cc6c5400b84e6002a11fc23f1b111a9e11f8d8a8bab08fc00545b78d6616da2ddc6b30b7516d63598d86896b23042da44ad9182175207dc0fb0b69097e3e8825e86432e24256427d84fa0c8205cc0150171052e0a58b18854312d415040f9824a03e2350c7c50f4e1e8a1cbc985072d02b64e780ac891b051c246469991ce28921d9c3b3163507460e88b228d1f1e1458c4643958a1eda302c137123d09c61388b2882d304ac321414182d205021f8c3f11645165646c85948b4f030447944ed907613b2274c83514910a2e098828a84cb36f446085d5047e2c6c65f84a90e0a2c04274860504ca26dc2d386b307e634c2345c8310e4919f652e8ace8c0b13a433e41d383a62c9a294c7910b3d02be09680ae83c723bc3ee4011964636f434587a9145a175411f81e31af600420f1c3cb0f9214a413289b70c0a2c040e684a90dee32a42a8887e80231a2c51685d5047e002c6de8d890bb209944db86b51602078c5918a2d0baa07343d48557127a2c6c30f83f30eee1bd437286ed0dee364c2f485e51b3e091c6da839d1b52193c0088511164e125439b8a5d0db5078e65484a8802302d40f18011109a0f32345cdbd1a62090c11f800b1af636242ec8265136e1ad45168852836717640d9467d84ca18144db4667906618f2331c9b704c906ce0d982648c0b362c3a145df904227443d045c781f617522d3cd8b1b0e14922cdc3b70d8d16165908d910a6228722b5c95908921ca44d44529801617646bd8d8889d3002c6c585d8838327140e044a9963632fc38282b289472ca41d180d482072c9c40b81028283054c0a0426189d209821f8c7a90af50e5e45a86630ae10b1e4418b1c834b2c6c1c581a4837727fc28886a30d322c8425681ba815b1a7c138400d801a2c643f1839714ea003458c85e50bd20e2405e8605094620cc51f8b270952292c17580ad07560b1c1f88453095a2c821f8c389039229d41c483f10dd20f8c0f088db10b21df2256c649099902b653a83891066292c52f82c7102e0b3433788590b8e02b40f044a9801a2c642f285e914ea15aa251ca750712144429a40ad81f205240564397872e14440068b190bca17a41c48a750a69114e3e487e28817134c3554397801a2c6431b8837051e21f21aec45b0c82114a173c4a30f6509ae05583ec83772c9c40b882f059a05ea006c691001900462d7896906ea0a0c1ae400d80220e5c2888b2704d60e5c58e8511001a06ec2d78b1b142d09ae41288e907c604f453a8b1b0cce23120ddc011164e205c302854b02c612a459388170c0a152c0b18397163a003453a8011138a06740dd8511017a283a0ddc8a5027a0b9c0f0400d872e00441d58b27001a18142fc85fb13321e843d7859b16360e24000868b08b629d41288b27102e137c4f582630b0a1ecc34c817b828605ea008c605164e273c0f98397001a1894092810d0a2202f454180f90d3e2c6c36c81bb10be00441668b0b0aa50846541821104d6079a1cbca75138a20cc51f431f84ce16bc3cd42c7938a21aa130ca570ea502b634f8a77015a28441d2867c834b2c6c02f89dc801b2c6c593800d0a5216bc4cc8a16801b020c5908b27001a004c34780890626069404c85b904c2129c58f85df1642271459388e90f0e2adc2528605072e12b41b8838d063e09442cd85a7058e102a2efcb27094a1a3c0068013062614a40f780bd0eb2283c58a83770cde094409e83830b8e177a0d2c08316421a3c4e28529002600345938605017a06943028b2711d2036a0d2c759141e0ddc337813d1116068416388b514961a8452c8b1f034a168a2efc5df03c11a3e29480bd106e20f442e45298a2220cc43c44ef963a05140b48263135a06521b7c50706de0d7a217c7ef0a6614a427742a789ae29c421782a68b0b29d45088585082a0fba33ec41507d919762e588508c8b1904438462d80a611e2302cadf164d) (q (ReplayFast.packedGroup 6 0xdc4175835f164e2b8c2d7880083c719640f1409d8c1a2ca41d284d705d6201419084eb02ae0e6c26685470822104c357809d10322c6c11a834315462a843198059063d200658e87a91066024c3e4865b14fa195407b42b3856626c234ac9930ebd192e59482b7090a14740a686ba815f019432580ae8a5712b425489b116361c1465f88130a6236f428088150b6d10064198383014d0eee0da89a51b7a15320a9c4d701220bac5888b29090a0aec155884b013610040a681530d2a24421bec1bb0e690a0659483bb0a5507e623281f880df0a0417584d706fa01bc504880090ff34c407d8cbe90e316bc4cc8a1690d3392c43446498c9218a2042c9fd010901ee0b6822300f521be571825890d716f4493454995121522380c1590e0116265908aeb0b1223d21edc6ef07b50d36729871f1d4906363d0818c845b2c840ab834c825b2c84032812d04591c0604488568abf157c3804861815a259241fcb271066124c3f188490dea1b9435440ef81de2c8237cc7490af50e4e4198aab15ba2b4c4988933072622b437c88ae83c71d240f182468f471f3400446c984f6279a32cc7ab107e191637a87a28c37179432c44c988ca218412b40a794fa1aa2051c0a70145122679685e10da2232422e89451e5a14844d384888793245c0f2422d845a1322042c3a3163a05b40ab8633099a191404283c88bbf002c2ec8d7b04e516a67258e5f0a4228a209cc95d0bbe0fc2095cca912ed01fe09887a9112204ac09a85a90ef6186c09c86c900fd21a6729871e8dcb1f341f044c78a021d5c29984c713b104be16d812e8cd70af42dd40b18dca02c437b40918042007c00c8b19016a0242263ccd50cd6334a1b9c989098e0dca118c0a1105e1174118413794fa26ba098c7a9026204dc560485388ca23c4458482f9cbe28cc4174773907e1dca428cb29085a3cb472f8f63014228cc417845d13711da672a8e670ed12136290893a90931e9454c4801963a1194142824f0502065458a8800851736a41458da6908f04ac098890a906b2ca455583a309e61f3a417c521144d209e54d84b48a07392c50d85030ded190e4be864280f31a9c03c8a86902b0fcc69848138b6a0fcc6984085810a18aa3fdc09905e5164e59085b90ef6164a3d1c13d0f451fe63d0835887ab05b41ea44c7898e1fe43a5463784f618da3facabd11ae244a24bc9b507c6125a3eec9f70f311f5e41988788fab1504752477d81062442323cd4b0ef916265908aeb0c8d105653084b88393364c20a419b9652205c53a8589033607223e5c5b50e362692390c5c70e9a1f0c0da8b1d1a5e16d439046e78dea1f8a2afc6e70abd1f0e4d282b4830f0a3c288818683b7076c4a347bd963602d4235406f86da01ba3ddc0b70a310ce64f189c70a6903c60788697067100565908157110a0a1400a47b79066246200bce9d144d005600b80150e662502395c251049e1caa3dac9ab0ded1e1e2f6804e8f0b2974521440b834a102a391c0bd0af512f652a84bd14810bbe17782ed066e226c31f82628e0f023c49045cf950a1a6a120c281048115ae2b585b51b350ad66c98d9b0e0e0ad2114c4e7071e08a21bec37d0112173a271ca3309c515e6763832d1d9115ae280856b0f310c9672987228647070c2bc406f849e135c191806f064910564d284148f0326944fb41b9865606e2392c16d10f91c8e36d84708e43364c6cd8b2114f60ad42b587079af6232a349ca6b14a2290a316ca750fc912263078a27091118861da82628647093c26b83228b9f093c26b831a88d72c6c04a810f08d516b658f877f0b590efe3e583ee8377007400d8b1b068602d4316404f91d206ea016c02d009e0412018ca5f077d00a60148031020907ee590822303f5168e6a187410eae168a2ccc52112c1165e3c28b228adb1d0c35a83f31af9138e51387230e49122675f87bb0e4110566cd879884633afc2fe8ed50702208c118439d8b321fca1bdc4e709c22cd2194c39d153a05f20dfcb23037e15ec0b88b1d03da17e4344431d90320ff2101c4f30fbd07e612782a883e32ca423a84a2837f2c8c0b88b1d0f522c7a0d6c9d50746257a059c1050f020422026cb1b016601320c4cb1d08b606b20c0ca75159905a672986c6820307c40fc810082472c6458d8705195232fc6de8b1d07a234bc58f84ff07e6364a07fcb2109c6080a060c82f01822ca459388110c422c8c0df82eb082a173c12887f501fe135c58f83b70246116c3a8851907ce0ca40a4878f063a2c6404787ab0b2e062c0f38a7d02d1048e58e85c30f5206244ab81810f1e0c8c58c837b0ad903fe2e787f504a2135c17581bf105e2c9c310881111da030459483b70a22000407f81230d262c8c28887c915ea122458d85af142e1f8c58c46939642133431986930a3205c453e816903ce2c6c0fa85a701351a4e3448b1c8b9f2c9c40888ed105e27442c7441593c22c9a0dfcb23105e2c9c310881101822ca400085cf037e2c7c20a45cf905e2c9c40888ed13a2163a20ac4d705d609441db85110b7a09c41908ae114fa2c6c52580bf10b20b341fe4271963a1ea404941bb92fe1a2a092ce550a05030658d8b2304e20edc54189cd10261444000882f05d6030459187c9001a148a060cb2109d62c7c060882f0c422c9a060c4d70c520c8431980c1024a173c3838b2715be) (ReplayFast.packedGroup 6 0xfcc58e40f79d6220cc65f85c716361c14593800f16421bc41b88e9d15c63e3476e844b1b7a021435386630b0a26dc07f8d31019615342de8a7d0f92147c32d86550a7e03dc4358851025204f43778841073e091a07fc3f316410276419865b023902161f9887e80d32c7459484eb074a2a7c3178297052a104404240638f5a2964407400f801e2c9c2528b1b00c6088c05a8b29074a13ac03480550b6601ba034c063165213ac22583a502ae195c58d800f013a057409680690a1a12ec32c84c9164e2af446b87bf0f5620cc0ab84eb044624a434b80ff0eaa1f8a07fc0ff03f607fc04c879304161e2c30d84d5166a091c5278205161a1e22034c09d00c62ca40ab84eb074a2c6c05a800f00d2046409688330283154431e412d80c60274225812d0a221434064412d813a018c594815709d6112c1d28b1b016a2c9c007806902322c6c0cb4119884211dc3178a9f0f9e0a54042406982ba20cc59483a5163602d452e8487100a0e6c1148127103201a4039409d963a027428883c2813b2c6c0318b29163a29744198487016a1ea404e885c80d31ea458d8223164e235c1e58aa1063e01a40298abe80d32af459388d70f52055c2758b1b04460c7c2b980530136221c2d7857708021d8c342812c80c7003c0318b270949018e590800f0232054c58e806900ba2ca42428b1b00be0e2c2868507074a02d4593826f097612ac0698141150a14744038267044207ac35d83ff06f20974031873a80d33ac47a0844b165210b47968edd0a4201a47258d91197e171c2ea8b210a62176c08c8dbd0572054c43f86a70b0a26dc3688e5f1192298c593800f0a5e2c6c3828d3101961534729871f016217f41c0860f0a223d8c6bd8e4b1b7a171c3538585136e397c4648f41164214c46c88f2d1b0a033c2a685c11ca61c5c50d85031d4e3afc75d8ed51da2208c3f987b91e663d2436686cf087d032e06585b482a70fcc5904119963602d45078833001e2c8458d8b270e5e21c42de86be81a7078c593406f965212142e7406980d2003c59384a480d32c6c0378b1d02ba0dd405a800f00d214342258b29074a2c742328b1b09ae095c47f8149056e2af4264872910a501a6175844b16520e940378b1d08ca05745908b1b016a003c201806911fe103c4f940cf8cd6032e2788ca880df0fcc5904069889605741d28a17071e02d4175836b10ba135c127829d05320a7c1f783e70c42212c4f2809b0cd2052431a82170b5a0462007c00f05d62c6c05a88330716017c58882f5141e0dbc286806908161df40828b1d076a19f429382b7165101a6175800f16360e2c05a82f51066135c1b8806f0cfa01a43d58b1d16362b3c2b38a5f0196033c069831b05c609344b140698896003c58d82eb10660e2c034806f05ea19f40a98b21163a2c445938acf14be0aac53a884b0a6a275421886a30b15067e3dd879e82a70bac17a815314be2b3a0a9cb1d14e20e9426b8371078a13bc1a1819e80df2c84007806f09e22c6c05a815280d32c6c05a810f011a201c034872c833f02e40cf406f96420fcc58e400f963602d40378083001e1a4458e84d3061e20cc43e406f9636003c53a883303aa01bc28887e50671075658d80b503aa2c84593800f102e29d4419844b09ae21f44e286910fd61c941d5885f054e062419641d5964e003c5908aeb102e29d441982eb06e22c743d48a5d0a2604a40a1859304d218ea037c2eb06e22c9c43886e706ee0d8a007c00f00de1444419863d0aa101be22586af001e1444286806f01932ca40ab84eb074a20cc26b8371163602d453e80311296212c45d8051019216bc19883fd00f32064115406f9642003c28886af08962ca41d284d706e22c6c05a87c914fa151c018821b002b228c4a5400f85d601bc59484d7001e0e94357862f064213c4590400f80de112c59483a50d5e20cc26b82eb1d3a3cb45938f63001e01bc4198a00801f2c8437384cd03aa34c4007824316522c846de84d3085a3d0429088331cbe3b7458d8cbf002a03ec75880a71c961cdc03c88bb1172394c2f985a91192212c3d7871f1d7e04742fb8ea51daa0e0475d88230c1e3b443dc87f31e923ccc7ad86cd087d0756327877280df1abc59483a509ae0bac0378b2103aa0c8431741d5889601bc59086af164e2c6c0cbcb29074a135c17584cd038e055c2758a7110660dc405a836b142e21c41c78ae706621464402822b048a2a2c40c863314121e141e6803d032e1bd443d406f88962ca41d286af14e2135c1f9806f0c5e1d441968b1a80df2ca4175844b00de1abc1d284d7099a29c40ea816703d22704186432d88b60dc4048834309de02e4312430d86e20df458d406f87e63d8c22586af13820dc4175835f10ba32a42568d31096a1a9c2c28d910baa17640ae8b29085a0e947a085211cbe135c74e8edd1e5a2c6c65f8a650e0a0dac1c787cb08be0eec1988eb100de366c16485a91466146472585ef1d7e298c72986030e3e0e04752860f160a3aec41187b91e923d6c27a84230426267c22a86cd1e661fcc7688ec71d920c34196873b022224fc230894a8d5f2c74357851107851abe5948b1d14ba20cc24387a90c1a217404e8b2116520e9426b8b2705d62b8c1b88b1d0f5218341af85af10ba2974419848710020c841cd85470d5e20643b18aa30a95200658e87a90c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x29d451f405d801e2c9c02989c5097e12941b8806715be21b4225898b1d3a32fc2e385d5019e2c6c11180b51f1a3b7472f80f714ea205c6c9805d0fd620cc43c8a4b01de1c940948a5d1d6219bc0a18d31031235ec45988bb081203ec11f8d850ede212c3a685d91b3629ec0f280d3049a13dc79f405d8d222c72029c0cf1636088c05a8b2902ae01840298055034a181c24283b300ba026c31f840701aa077453c405380c22c6c067800f164e01d40dd884b14fa026445d808511ae208402987ab0c3627bc32288da80a7003c593808504b213cc46b8b2913da01d458d8061109622ec08880cf016a014c082838f070a16bc53e815700f32ca405a837110660cc403c88ae810b01d458d8061109622ec53e8b27010a20cc07f87e2810b2c6c03a8111016a0dc407e8e9d019e014c082838f070a2ca4030807b1ec6148472f81b5010a112c2168f41197e171c0078f8d1dba3cb45938ca90e760cc42548827011e1d346de8265136e17cc22e80af1c9616a404e80cb160d03fe37a86a8819707241a640af88ca0a1412780cb124101d658d806100ea033c007844b164e02bc22584930f562ca41d187511066116c58d8223016a2c9c37c849513162acc45388870b5e097c3f140af96520e8c3a8837108b611dc0ab80b50122252c39a809b09be262c41a835b13a6209440c83e30252243203ac00f164e01d446b8abd12ba02bc2d58749092619641c9865313dd02be0578e4b00c206d40428cbf0b8e32a407f84a9104e02747298dbd039103fe0578521197e171c2ea8ca90952209c35385d91c9602143a685e100c206d4007809d0f861b4472f88c914c62c9c03a8b29089614bc7b1842d1f1a3b74796871f016217f41c087130f72208c5068ed4815f003c593807511ae2574410813d1636018402483750896033c5948157001e2c9c03a88d713da09642798657010a088c05a80af0136101c24180fe827b1eac4e8855a81ff214c26e84db0632286203ac061010a033c225800f1f1a2c9c419814100e9032e4ea863f13160bb458a40759d3a3d8c72f81b51b262ca40ab842d1e8232fc2e385d516361c1476e8f2d1952024425488270d4e1d342ec80751c96148404e85e10be61f0c4d2845d0b52366c5838ea50e3e394c75880d311ee27a46bd85ba813b237422b8d3080eb2ca4048809b049e119414283eb066e03fc1428b290122026c232824f07d60cdc1b880b510a611b426e84db0e6a040404480b910ae044c08a868080c3033c5948157163602d458e87a9013a089c1d1847700c20154303838b09460a3c03781e50ace11a42728509089e1d6c0db875c80c3027458e87a9019e003c09680610df201ca030ccbf0b8e021469780fb0e9a175435385d914ca2c6c3828ca90e420b2472f8b29013a112c0678d93085a3d040078f8d1dba3cb45938e9d00ea000c29085f31d6211740308dbd1c963a74065882f1d7e180c1c08e530e3e3a945828ebb104617743f98ed104e214fa03ace9d1a5e299458d8705197e021407d8ca90e42171c3a685d50d4e176416480cf1b2636f406580a108ba20bc0078b1d07e2112c594842d1e823e3476e8f2d164e297403a8e4b1ca61c7c7528ec1160a180c41182c30bba1fcc09e88330cb504f608e8ed11d623aea096cb2908ee0e8c58e87a902ae2c6c11180b5164e096446b8abd12ba13cc20b892b0a3620d451b8a9f1032104c1a180ef0136000c0dd8053013204142d783d704d20d42077c88708d616bc577406186e20e8c11180b5049e0a24022845905060aa4077844f00c101d61b88e9d197e171c0428d2f01f61d342ea86a70bb20b242258b29013a0e8c58e87a9019e055c2168f411636088c05a800f1f1a3b747968b27049e0a2422c8283027e03bc758812d0fe2221c04a82310682019c03a412d88b2093c1d184f70136262c49083d913a62744369894c82330bdc58e41018e6608ea03ac075071a1af40fe40d381ae1222065ccbf1a5e03ec58e8ca914ca15aa04ec45716390216067800f164e2b8c0428b29163602d402a81a50c0e0e2c02f810100de27541d4886d1221021665f85c7001e04640da80850d4e2c6c38283f31a62032c29285d50bb236f44db82c9164e1bc41b88e9d1652033c05a8f8d1dba112c069807b0746116c04e8eb11af604b409e87ab0df104f6594842d1e822c6c7968ca9129614ac44d8067046104b622d83a3164e2c6c24a873113162adc559894b0f56156c3f187ab10661be441f88490ec21b9451a85630e561bf2069cb27001e1bc474e8cbf0b8e04640da80850d4e2c6c38283f31a62032c29285d50bb236f44db82c9165202d47c68edd089604b44ea80d319521f2453e85470062086c23688a301ae3ac44288d7b0a5504b6419863c82330fcc58e40ff93aa18fc4c58b14819f2c9c0078b2106e22b8c58d80b5019e271425f886d01ee0e2c0c782b110f903de0078b27138a2b8c436890915662adc1b887a310920f8441987d7025219ba077c6eb02e61d62067cb1b01ee2ca405a8371089603fc02e80cf07e62c82067cd31019e03bc0c783e9028a0cda067c44b1e5a3b746de8cbf0b8e003c59080850d4e16144db8b1b0e0a032c2a68b270de23a7405a8b290716017408c8e4b0cc6028422e8e530db610b42988d911f1a3d8c37685c11af6033a08cc24f08ca0bbc36440ff9642) (q (ReplayFast.packedGroup 6 0x2c6c0078845164e007c05a871d0046043c0fa8057012a088c23c88070ae60cd40c0873b1652023c0368157157a03d410380650de2029c102838306b200043bc87a080af007c0078b27164216841ac85fb01c500e60078b1d00721f9c03e4039801e2c7400f8039164e234c09c4039803e003c5938b29163a211434987a9163602d4011810f03ea015c04a822302ae13ac23c857300b2029c01c8b1d0f52266403a80cf03ce056c0af84b914b601ba01cc74f03fa00042bd820f0f221e82011c00f003e2c9c011839913a2234c41087a106b1008e0118b27001e007c422862d09da1fe2011c0231636003c593801f11a62ca44f680390446055c275805f090a0a044408b090d36025c504832680bf003c59389990072007c4698b2913da2c6c05a871d09d6055c011805f109629f402888bb070a0e3c03c405f801e007c2258023165200e459388d313da1c7404d88050906032201cc00f003e2c9c4698b2913da008c58d80b502ba04bc24280f900be08840a6801b003a010c42582dd00720abc117414d96362c9c00f800f0896008c4698b2913da2c8405a812f090a03e41c5815d0481017e5948b1b090a03e41c5805f02ba2c841d982670132044408981150c9613cc270837b05e606bc230877f041229e2097cb27003e003c59085a106b217ec071cb27133220f459085bd0f9229f451885b90ef622341ed844481bb29f40ba40d988ca1e6a04fc2350a8d015658d80b500a901f63d4857a80df234c42485470f9a1d8c3b282a480af2c841f98b1c80472c7453e8512803f003c59380230172008c007801f13aa277a01cc1e500ae04ba011c06f04162c742258023003e003c5938b1b00fa116c0eb809f01b200e445f40d98046082c58e807d02da112c0c4806f012e2c6c0eb847f08b6088c02f801f001e2c9c56386c103ca054410b821910961ecc12982db05ba091445f84d70626142c1df80dd0f1d01f6007801f107a01f204fcb1b0446017c3de407d94ea28fc4e2406f80de082c58e800f0046007c5908b2711d2061c0e0406f801e007c5908b2711d21c345598ab7107a271404f81c1001a148c2bf87cd07f20da43af403989ae2c74010803909de0c4a01cc24d033d008e0078023003e2c9c4228a75102e23a456f89c503361972011c01f164e205c0078845133229d445781810ae6082c58e844b163623a456f87eb016a22fc2368a7106860c7c111801f164e08d42c4401f9652003c00f89d5074627ea00fc00f003e1eac2ac401f963602d41058b1d00722c6c00f884b0bd6086c1c58b1b0222159a00fc00f0b0e2c6c05a83710072003c59388e916362ca41058b1d0896008c58d8b2904162c7422584d714e2252c39a846108c6007c5948039090a082c58e844b001e2c9c474806f09e618e4074816700fa206406c8b1b00be13ac2738b2104821d6c4e4838704420dea011c14d00de13cc31c80e30045053600f89488047017c5948485164e01bc07484f30046224c12b89d113a61e8440440e392962da40bf81830d1e038c04d80890466282201cc00f164e082c58d8b29163a053401c816d08b608e402181b1032207ea01cc00f164e0dc458d820b163a02d401c811101fa07ea01ccb1b046200e211cc00f16362c9c474820b163a112c05a837104621d4422d8477164e252c39a84df11362b2c08641fb909622ec4cc884514fa07ec4544231801e1e1c59340398896082c58e8b29001e2c9c4cc88e906e2211405a8091013608c4545846f090600e45948b2704622a2c018894a8073137c26e84db131618e43ad89d113a613cc56e8ad30e761e8401c808f12e220644be88af07c2130c4b9423191d20244594809b0462252c52f8a4c8463226c31c8b2109e6145a0a6cb1b165208e40078371029a2c6c42280b5022203f41188a8b0a7a17ec2fc825e8463003c1b8814d163602d408880fd0ab2003c58d884504162c742258b2901f2032411885fb0bf21e7212fc247147d097619888fe829b003c593878716522c9c225800f04162c6c0a684831516211405a84d706e22c744a58a5f0e1228542fc80c90461053647480b5163a2ca4538837104ba21145948201029a059c209807d080e20642798a7d0cb909763c3873484af18ac54a81e4845f0dec117424196362ca453884d700de22c40f284f309c211840b3875b0efe1fec4034239801e082c2258587163a1d4422d816d14e2135c288832d0dd508c628f8b2084570f741e9422988b2126a105c00f041601ca0eac60f03a9082e3c683f10bf2091a102cb1b0446071431987c700b211aa0ffc71b151907ee37a854683d703ec38d82b283d30234197843683c70c24182826283bb397c29085f283ab04fc48082131eb613d409941bb89f23b4c11c41b79da20b420d6c6191eb106963dc8612832f3b0476b41739d7e18020a9cebf1dad050e2ea85da828317542ec400b8016176209fcf8d0c2d04f67c685d282673e342e8413186e62c62086c8bd106903be2d980ee80e301c459040ff876e0c8207cc50d045102e61d581ac8063116c0184013802602e207bcabb07c9034e08680f8819f04c458f40cb85d20902057c453164502b602e85b6813b02b459440858d322c9a03ac1330c090186271882e80bb12d42da405394be0f62007c00f164e2c6c05a805315be271425f886d06e201741c5818f0562) (ReplayFast.packedGroup 6 0x26f201bc1f50b4a0f22014c029163e016c01b8b2280b701c4043807d017e07140e3849f096612dc5938029163e2c8c11b8b190f5601dc28685070a221aac548860d0a8e179458d823503220e2c594888116262c6c1c586ab00ce29c41b3831100b6079428c881d099e047c3b340bf96322634590407d964e00a458f807d1652129203ec071010e02fc0e38b19038a1aac58f8587163601f205fcb1909e22c8203ec067017d01de58f823716321eac2d589891006052c56480f080e300a459388d7163e2c8c58c87ab12ba1d2429e402980522c6458f85510ccd00a658c8b23005214443d88b190d4a2c7a033c2f10d5900a658f8b19164e2c8c3d5853d0bca17a40338b19163e2c8c014811880cf2ca41c4845110c100a607783a30ea2116c5918b1902aa021c3f187d1046a05345908b1f079e0e9c23a8b1b071632fc3d5853d0bd2179405e85090a1e36f4593813b1dba392c25685510926113c24a898b156600a40ab8747064e229a014c60b1a8601fc067807b0e6e394c4db86db0da2298c0338adf0d221c9c420802905b20a3403b40679e5a3a74729816702da0e044c5844f07461d4422d8b21074e11d458d838b0a12143c0f88eb10d1200a40f280d71086087c33c811b104601f403381ab08b62c841d18b1b1086087c038811b0cd21cfc0ac851906b6052412888190d1a20ec2c740779162052410f873e80532c6c016812f005201dc0c9415596322c7c59187b10d4904ee58c8b270f0e2c8a077cb2711a22c7a070c9bb1395025e0fd8aa4810f021c58c8b1f0aa2199a043cb23164e021c58c8786810f021c59181af163207f458f80ef164e025c56f881708b62a0c27483a30d4a17941c487750d3e0384069409789d2025a070c0e1142103be0438b23035e2c7c5938b1909d203bc0aa4087810e2c9a067cd9303aa366c280847b03a102c64348ea50161021e10484ad027601fc35381411a86021c2908e5f035e2c8c0fe8b1f1c962c640678d31035236f415c8cbf0be6061c29289b71192298c1058d7b0305082e43486a50bca13a476e80b11d4a3a7446b89ee81633cb47258e5f1192394c43480b102da0e04594842d1e8205fc4118493106607dc2a88901079e21dc037816b1e8a3ccc4fc87f6819f2c8c58c84e9019d07466c981d51b36350c6bd81d084132c9c58c8b23163e2c742748689163a2c640d78b230aae1eac2f288ef0b3a1a8432685810fa2263c4c2812d15662b4c555413b963e2c8c5938087163206bc4198a7d03ee1f8c1e785510dea21dc24a813b0d51055658c87ab163a155c1fd877507c627341c488bd0e96167455b8ab30d4216044c2812c827722d428a40879646021c58c87c90fc5021e58c81af164607f458f8b21163604ec04386a50bd22c9c04b4087851e1eac39187e30a7608d459383a30ea20e9c1c58551089e262c0aa812f01d2016c1768086825f169c097413b96322c8c58f8119963a1eac2a887e30276297408c864f0dc6256a103cd931b3629ec23d82b4840b0b1424b41ff957612542b286a483fb06bc59388d1163d07ee5f08aaa83cf107c59441d580fe0752034c24700d1033665f8b1b089203320c1cca703062c620eacd7b1b0906260c481e683a3329c58c84c70fb9060e02c81830fb9057602e8d9a806f2c6458e85570f56262411b803702b906262d58351031107062e0847b09fd01663ee83d108f634c402c41b1908e14fa0d7cb2316322c7c3d581b1163e2c641d281af0a22070427586288383263459041b18b2e2ca20d7c5510ccd067e59085b90ef60bca0cdcb29138a066a0cbc8330c7a18b44e381ce82bb2c742ab813b14ba05740f0419194ea1bea0c4c7ff0fe9061e653807f1632168c4d2818399aa334c3f786650fa506062e5885a82ff27e40cb416d9d6205ca0b3c6c708e102ae23083e707da02ac21281e4826f0e1409b415f866e1b220aec83b04fd056e1c586c882a30e941ca414d8f921f8a09cca350dc612e209bc36706c902fe1c580bf08d104be509802a825b10cc20a8b36821b235c59340f9949e29b445540f5906604da077c9a30a9d038e3b48ea4819f193c34440cd8a660982037cf5b00dd032672f884c814f10b4250409f850613ea04bcb29013a1c9a020cb29138a010204ac0e10db101e6480807880ff12b43d3407595c601d203ecb291e82106c0ea407b8d661d0a03ccf5b1e663d14037407591ae2aaa037c1a507bd01b616f827680d32b8c4748aa480cb23a44e2886480bf04cc1094059815a140202bc1ff096900e67b184f4803f3d6c282400f9d3a1fdc5788ec71d921fc42e4832b0f061c5a000cb27003e129401c8b1d16362ca4000805700f6055c1118477003e003c59388d313da02d402c851100d101661cc85e304b22af435e84171476043454b881901dd015e00f800f164e2c842d086f100722c74000818706b217ec07140398f52007c0078b2711a62ca458d80010072116c02b800108b6003c00f88450f5211dc59388d313da1bc42bd83d512ce297403f4057964215ec3c685f913de134c288822d0c4a166a01cc00f164e000400f80cd1332234c3d48b2908ee27b401c8b21025a0e6c1ac881914ba189c3d0867f0abd00e6007801f164e16841ac85fb1019008e569825880032c6c0078023000202d43a3823503a200e458e809080731ea404f40018072))) (q (ReplayFast.packedGroup 6 0x14441db84eb1646020c26b837105d618a407f8787018204dc0d6833108b622844a582450c82169c31941ad906226645918b1d04e21ea43bb87a10cfe0b1c1d086e30dba0ca433a40698ee2134403440799b26397c32f86b70d8606b2032cb271d6201940b581c50b922ca47a081b7085a01e211cc61f0471076e591878d0f2e17e43bb41bf83b61b620dcc41d037100fe01f81bf093108e611a85b283d72c8c0f58776808f2c740ef8145008e227211bc13f05ae265a119c0e501ce0c6418b81270a31081e20e8a27040d08c615d82bf080908be088889c809f20cc53e88e9009e29cc31c801482f72c9c40b88a50ade0fec56f817a844723a4111422d829205f2112c459049e09e41d84223904a19ca110c677058d087e40b8adf150620e40bdc3e302f506c633c81b102e5086618082d2829f0adc0a74039870200e2107c41d064a081e1c08679040d082e42a88a30632214a104c381040f208c02fcb291e8210b402f41fb944e07ea0c3c7b5035605cc0c3414f96521aec3a9814f1585072e40581ca815b02b4280407180e20b52102c3a5078a135a056c6b1015906d658e85550e1619c40da41ff9456071a043c08711361d440744053963a14fc49785550e16123425c841300a507ee0d5899703f507f63ef869a83f705fc0c341d98222043c45841b5836a2c720aec07f1a861d5c0ae41c19a8607640e041eb8bf217ec12341dd89b613741818309143105760ae870f12f5076608586b0836b15542b041ad8a42265a043c8e9010d02ae055842883072bec57e40a793ae029a09ece5f146606d2053c1830c2a04f40538212832335ec6c9865f1cbe2c7c35b86c30a42265a053c13303223d5c05381ac803f21d400f40a7814e3cb2005c27300150756359800a80af015c35941d183261aca0e3c7810f3105ce33c817f0a5e05ca0e2c13b02fe3aec15141bb83762c7a0dec99b0a9d06ee5918033163206ec2f485e514ea1bea0ddcb2316321eac2bd41b98cf2061a0bcc99902f106d62908154834b397c4ce81b4807319e475d88230fee00e20c3c3811046017a0c0c157083a0c947638ec90fe206e40e4413f824a1f5202fc901034a017a071ce5f01c5017e09f818700bd05b641181810073240435c8f57007100ce0198b1a8073185401c816c836b14843da41af8a4204ea0b9ce9d132d05b60b9816d042506ae758815e832f0a841308e5504e9015e256805700fd064e3a085c70c8d04f67ae813c80733d7401c41919eba14120c4cf5b0279061e7ad803883073cd47a241759caa1b6a0b9cf63134104fe7b1813e82db3d8c17c416794c605ca0afc5f502e5055e22e817282ab298c2fb405d80ba14920a6c9a50a49052e2a086f682871504753413b93563a9a08dcabd037903262e280c880b3046c02c412d825a2c72098c51103fd04061248100800f15e4003412f8b76042a08fc8491645046e03b85d681e30b240ee40cf83660772019c033165203c459084eb019e00a458c8b1f074a18a45058587144503c60578b1881df2ac45698aae819f00cc2888b1900b62c7a039c25b05a500ce0198b1e806f3ac40dd403380662c642a88666806700a45938b2311a200dc58c87ab0c1a2c6c594844f088e10e43f1893d0af615442f285e9092a2adc55980f7029204644c587c50fa2093c570803314fa20cc1f088770d522cdc3748995119e1a32019c0330716057a01bcb2716322c8c3d5872311a22c6c5948029049e24f43528551019e262c24a828706da09b41b182cd14fa132c17480f700e62c741c881451282199c4198067074619042d380371461033e0148637163102fe72f84ff0b3102c655e8074812b0524447408795c6025a03bc1eb00fd01c6232846c80cf13a441984930aa207dc0388495079e21dc4088ab30a2a0f844ca83fc8053019c58c8b1f00522c8c03b84e900b60304038c7ab0a7a1794343406780ee2c9c58c8b1f164601c4274806707c612fa03ec1d907c101c658c8b1f00b62c7c58c8b2700e23a7446b855112b901c658c8b1f164e2c6c468898d197e021c58f8b271646234403b827108b62c6458d8b2907460804038815708ee01f43f7853303ca229c2a8849d0f9d021e01485211cbe392c03b828b095a364c0a1807f1a8601ec2f085f308ba2c8c58f827103aa366c53d8b19164e1e1c76e80b100e101de03b8b19163e065c0438b19163e2c8c3d58077001a14f2043c08700ee1a4458e408780ee2c9c58c8b23163e13a4043809d07c612fa043c4e9040a116c1d18adf1506271439382d90d3e025203bcb1900e201dc0438b23163e00a45938b2905d629f441987ab094e12ec24981f700b6154407f8723079e21dc16681750b4a0fdc1cb85150a522cda03bcb19163e016c58f8b19017e2c7403b8e9d1c962c6458f8b23164e263458d8b2911a20e8c3a8842f00fa350c2ef8ca700fe01ec2f08cbf0eae075410386d108ba00a43c380711b7a033c10540b19b7a033c05840bf8aa201ca03ecb19163e2c8c593898d1b2632fc01487871dba23442908e5f1c96329c25681b503d61a9c3a681410bc217cc22e807d0aa201ca03ecd31057a01743e18d9b1b7a1e640584077964620cc5938b19163e1eac4c485ab046e235c55e8aa713de20843a481310b2a0622038cb21015e2c62033c67b05b1016e2a88666809f29f4112804f0bce) (q (ReplayFast.packedGroup 6 0x2dc2f88b29129502de3cf80b7165d02ae22d81470176137c05583ec817722f45948750814722f424a8aab16522754279814e80e301e419f808300e2003458f8b2712a601e428483490a1e0cfc47480a300da2b7c06d4071816a01c42ac809080e3043c2578b1e80db0024041804903f224f405a8b290ea201c4260899910620ff440c840d0176085c02880d90136079426d80d106b601b40d140bb816a17343fe8224814723a448d834513861e8429e837f0a86188c34588730a7101e60068079008e2c7a03cc0791642028c594822701062c7c49e8087004d011e4688b26804f0e8c3a8808306e2116c05a8009004e0ba411e8245026e1cd41a1833101fa1c1c39d40278106024412a800907461d4422d80b50c820d7423381c5008e009c45384db03ba04dc51740478c82024412a83710746116c05a81df113e011c0a2873b042e078c09b873e810f2ca41d180b506e2021a053c8e91042030a051c00d117e2c9a03ccb271332003459388e9036a03ec2a581c313a61e840564015816a2c7c49e866d06e2005202bc17101761bfa006c08301c22c7a004c083037e0a3c0048b1b0e0a0a0c1aa833d069620dc6a18b271d6204a43c388e903a63d0403f8b1f1af600344a9805700ca01e401b85f90bf6028c40883fd048e29f4525885908f9028e041800d16360d541a9833d0bf217ec3d088d503e61894043407981062c9c58f800d12a60024474833d069604a40e98b290f0e2c6c1aa80851556025c26f80910ea2116c07481d9002603f4312892d0a79015e59087c901f61dc424080850d9500de56e8ad31b261e1c65480570d6a36f44db80cf11d2148472f8e4b0f821a2c29e87771d3a25d44be821b0f4a34c42d4871907ba228c0d481570b6201e465f85691d7605fc4ec811d147200dc16582e5014d021e22d8b29044e1d4412a80890026049c089811503b20d0c1ec84db030a2bfc59a80a306b50196593800d12a623a409481d316522c6c07d886f092207a4043866d114500260048b1b01320a3c1aa834701062c9c3b5857305260424088810f163e0a3c5938817067a020c1a5812902f200341b081db1502226456f88e9031a15d431c81e506561e7a004cb27001207bc2fc8b2901062c6c1aa8295052e2c7c3c3853d001a086c04888a311a2116c44e4009964e0d541a38009046a1f143e88293163e20dc147833d01060d2c0948b1b01320d1c39c811703d615cc2d8800d11d2145411587ad12fa1b52004c33d051e020c1a58b2702522c6c3828cbf050620dc0df8d43163e35ec2c3861f079e36f430e8a530a8e32a469887ad12ee397c72587411a86074435a89b71192033c593800d1d62148402c86c30f6a057c00481c104c2364c6aa8d570b722edc0e58714801324547968eb1164e148438b81af1d76054c16189ef0012091c43b8e9d00c907ae4ba88b50ae2248c1fe41bf82a22c7a03bcb1b197e1c1403b406d849601b206acb29090a03520dac0fb154906b607d8aac83372c8c0cac7c9032a1f8c58c4195806a2c7a045cb1d08b6051c0ca808b07b100d601a89d5138a26ec1f98b29163a1d442368a5f078100d601a80fb10822c6c0c78666806b1f2407d8b1f005203843b8819b154a2ab401a869d0e7a151a0cdc77109a2091a0c6cb1d13aa1d4459489cd139e1b2a0a8c001005103ee5718b2681ef03ec6a183d103fd034e76e8206815b2c8c3e48522813f34c4056408380522c7a000c001164500ce58f80299632054459381bb006600a40418adf013e116459185e50bd20e243ba8aad01ee0524069409f80662c9c0418b1902a22c8c2f285e9071202743ba408382a202f404181bb0052144404f415196462c643d5857a810724f458c404196362c8c22583ab164e02d402080e1016a2c9c041818d02a1010659087c9008202bc1f98547163a086c22d811e831b13cc275819a8107038405a8833164e144450b808302a216bc18784eb03e6087c594415187561444324885c81c30034593403b816a047a006cb23001a2c840a8803b031a2c6c070881a831b14dc3b8848e82a300345918b2107e62c743e48b2902a2038458d881a82a320f4268866d059e1dc458d84bd01822c843ec8a7d0062047e45180ee81c300345918b210f9229f408f85470a461eb407040ef88da135c02740e18bf617e44cc88310b7a2c842a98583033e16e43bd8ad9111a0f84467404f81221f82006cb2706e22c8c0068b1b016a20f40708a211652115c3338435163a274c4e88aa114be1e8455a804e818327540a8400d96360034593407d8e8232fa006c07d16460304006852281832c8c03e85470f56206c0c680b50436228c1b8868f16462ca429185f90c3a151c3d687a514a60edc27589991062030436584d708b6026c458862315b61a0c0778ad515ba0f8418e418d96462c7403e87a90a8d040e4ce8102825b0634591406180c21fb4513407d903601f2081c7b505ae052a07fcb1d1d8e3b2429f894f12aa06d42aa8a67025901f65938b230f8a1f440d6876b0dd220c44cc881707fa03fc40b899915062c8c2cb88e902060ef43d6807c81ff2c8c0d687c50fa22a0c3b586e91062266440b83fd116a22dc07f89b30c8610f40df41ad835a2c9a0e2c83114ba07ac42741ad965206b423a83b709d608d41c580b500aa221c0fe41ad88962ca407fc227016a) (ReplayFast.packedGroup 6 0x2c8c0138b1f018200943e4854704362c6c5108b29015e0fcc58e8a7d0062047a013c00d01e9006600681bb163e0f0c58e804914422ca4012801906ea199c225805b13aa01ac23282051636135c0c14025801a06ec05a8b1a80330064551800d0ccd006610d800d003200341e14019963a199c5508639001a06ec58f801b1636281c1e0886714fa119433389d50f6e016c4198a211652151c11a860d06ea0f1459380190d5215cc1338385071e097200dc005163d0066087811115f900360068b1a802b36f407b8cbe801b020c2888b1f00820a3c3b6400581c200a2001c385020900060068005164e25b458f80e100122c743c68b230bf2245421683a31af6000400a83f31a5e17b45328243039a08fc2b683d10f86350c09181750006392c092814b028236f415c86d10356364c5908f2d195209c43d481db00a63d0400c8b1b0e0a32fc0008d431c961c5c160805503e2083200cc1431d6206c41618ebb1472240403786b9036e17242c88e9c800b2ca456f8b26800700340018b2915be2c9a001c01b001a006407d8b2112da25bc4b48009163a2c7c3c68b230bf2245413887a90c3e11641278005004a023c4908413000611640048b1d16462c6c1388375050625bc4b481f503ca011402a82a9164e00bc170803f1032204404480cb105a04b2001c08d164e079400180550cea1bcc1dc40258032006c58f8b2312da002458e878d0bf2245412784590f5217fc01281f50762026c26f822d07b1009600684f3003203ec590801b163e2c8c4b68009163a1e342fc8915049e1164138896f12d2009c04083af0049009e59185ff0012006400d8b1f12da2c743c685f9122a001458d861f0f5209c42f6800d01f62c841ba80bd06862c9c0f280eb0472012c09c8552800b11645918b1d163e1ea4002829b08220524114817d044100963ef83571032230a00dc00d07462ca456f8b268033038458f4015963a0f446a18d2f002a36fc2f68b1b197e32a438282a0802b2c7469780f7197d0036591896d0bf217ec40f80e1163d00265918b1b000f2c9c0048007014e2c7a004c08301c22c7a003c083000e038458f4007800e0d3c17482ed164e0054004800d01720d7425f8b2908e61e1c0138b1e800f001c00c4015808e2c7a003cb27000e16fc00680fb012e2aac26f8aa513aa1dc43cb8015165100665938b1f001a0cec0418009009a0dc45908b1f00360d2401580190112254c49e80911af602d400680070132116c012808306e20d24015850912a606fc49e807f0122002402680b5001a350c06380c501561cd406183af00da3ac401b4025804a00f43bb81d7005a2ca41d780b703ca022c0a3816f05cd00f64cc808901220dc405a80250a7a086c076803d005a2ca42458573016500b623688971139009604780910bf217ec08381050f2e2ca4236809b01d21cd41ec8315122e051411d821b004900ae04180b5000e026408880fd005608d42a3401b963e24f40418009009a0dc405a800d008e006c08888a30026249401385f90bf6079a00dc0090106087458f80b50e06011c22d8a7d12a624f4590804d06e200340038019005a006c0bb8b290aa60ebc10080b70e69013605a850f071e1c0a00cc083016a0dc458f893d0e76045408b811312a60244590800d000e002401687030a12006422d8437009a254c45e811b01520794055404d965211b4458873f0fb6037c0c28426805b254c49e8b21001a001c2d78349071620c40f5804714fa0f3c00d8b29013a22f444c8179091606f410f88170a2a273436586e9143e0ef200dc45b01220034041802711620ebc04340199576190c1a2891b012e028c4e1893315ba2b4c49887a1106214f421583fc801b23a459340079636003459388e9003601e419f800d164e23a404180b5000e010c00c88bd092a2aac4ea84f3163e00b449e81f10fbe1cd2016c071037e350c0068b2711d200644148d7b163e01fc5558495117a3d040418eb1016a1c1406885f90bf6091a00dcb21078e2c3c0da88291652275426f801588b6005404140198106001c0218079067e003405a8b1f09be2c9c49e89531576116c4a588bf1651001e03c833f001a2c9c4748083016a2c7c49e895301b606fc0068079163e24f4654807f164e254c0388e4b0a120d241a7850f067e23a47588083016a1c140048d43011e02ec0018019003600742248521022203f429e896912de17e42fd8055020a25dc0168051009a1e5c2b98b291e8201942d8842d084e03646de8d7b04e61ad44db8b1f127a32a465f805902d2397c36187b51d62002c15c86d102be364c59388e90bf217ec48a8f2d12d22af455b8e9d002605cc0c882c31d76021456e80071472240403786b9036e17240e28d31017d02162a5808510321e84318882c81b312542a281a70b3e06641dc87a103160c8a05dc08f037e2c7c49e807f12a635ec284834f0a1e0cfc4748083016a350c01b821b0a7a17e42fd8797122a2ca422d80d90175036e072873b0436044429e85f90bf61e5c48a8b2908b6036459382470929036626f894a8177116c47480bb122e1cd201bc93d11d21c1403580e7006e2c3c540809712362aec1a28f411386028c3d080d0806f24f4073806b12a623a438280ab03ca030c26f88bd1052125455580a31e82266441880370bf217ec12340d1933220c401b40c388b6)))) (q (q (ReplayFast.packedGroup 6 0x3c405e87a90a42397c76e83711d6200ac4758825003e26544d1844b1e5a008458e81511a5e35ec00a4021946600845918b1d0f5205447638ec900ae0bf417d895112ae1f1410887450b8500860aa8381009e29f44198a5d07961a4436f899119521f243e28b291e8227546c9842d09fe06944ce802f104600643fb8ebb132e04ec74e871705220c2c1838459045610cc1f0858d07dd007e2258b2716462c740a884571636007c7a08b291d623b7465f8dbd1a8634bc12183d1151a1a9c0d4814d136e1ea41388f2d0746014c010838102a22c8c1388b1d0f52115c1d18053085a00a438283d11a5e36f42908d431cbe013c41983cb0cb6037465487c9026a19446c9876f146613fc0d2899d005e208c00c87f71d7604ec6bd80c8805700a45918b1d02a22c6c7588edd164e1c1465f8dbd1a8634bc12183d1151a1a9c0d4814d136e1ea413885211cbe16bc00f8b291e82013c41983cb0896196c06e8ca90f923cb429f81350ca2364c216876f004228cc27f8381034a2674017882300321fdc75d813b1af60322010ceb1163a05446a18d2f04860f4454681d50d4e05346de89b701e2107409e8e9d03922af403a401f964609c458e8a8307f605ec38881631072068200ece9d1d62055a00cc60f13ae112c00c8f2d003d006e00583c31639002e006800b03763a7458f8d7b003605445918dbd14422ca47a0837100d2018c00e80210a42013435a81b3005626dc07d802d09e214c43e480ad07e63cb46548547085a0934208821b163632fc04f80a10782199c53e8a5f13aa274c4e8803f11620fac76e863902ca091c36b81ed02b2016c72f8a3300821b0c72580490666040202dc23111c100ae6c98521163e01a4591815114423d045948dbd1a86006c6bd800b03763a7435a81b30cbe26dc3db866700b6115c796803f195234c42168edd12ee2c6c65f86b70e0a0164050817500c2010401581251cbe056c725402b933a00ac4688b2680c72c7c03481bb06e2054459183cf144236f46a1801b1af63a7458d8cbf10661d0448c86b503663cb44db80630892148408880fd00b6151c65487c90fa225dc59081c700aa2c9c0508e5f1d620f043338a3314b2293c01f816b01a5018e0318b1f1b7a006c6bd8151197e1d0435a89b7164606ec58d883312321c1403483711442350c74e84f107e632a439a8d310876066c32882611cbe033c4178175133a199c015803f1db9018e5908d93163e083402d8b1f1b7a006c6bd8151197e1d0435a89b70366197c28080a1164606ec58d883312321c14034837114423a746548735021610ec2e0817500c2018c58f8dbd1af605440dd8b1b0e0a32fc6a1819708ae34c2031c02b1dba00fc4fd402b9e5a3a74015806280d306ec05a8b1a807f27444e9806c8017002c412833b163d002e00589d50ccd002e58f805b1b7a006c6bd8b1f02a232fc3a086b5136e06cc0dd8b1b0e0a20947968b271d62002c0348b231a8612fc1b8806b1d3a32a44bb803f014201c4290811100aa228c39d8e5f124a0bfc3338a331d8e274c4e889f5040d01c66de801b1af62c7c0a88cbf0e821ad44db81b303762c6c3828ca9104a3cb45938eb11a8625dc01f80a100d6024459184bf165210b47a083711d3a026c0388b2908da297c1e040718e6a03a406b807113160bf449289d313a21e8476e81b9041e20bc0398e4a80e32c8c4128b27097e2ca47588f2d00d63a7407480d713160c244e989d10aba392c1078edd00db1e84032406982a2350c0dd84bf165210b47a08dbd164236442c280fb0a6201b4002806880db02bc1f98b1b197e26dc290819f1dba32a40488d310e0a0b243e984fd0ca2065c0ba80a1008901ae0dd80b51635019658f8b2711d2019429e83cf0a46264441e80f90d2a1eb4463406580122c741f88b1e80c706ac0bf820880b305440e0802880af024c07f4051930e018a027c119164501360a8807c809709940144019803200340c4404784662c62022c187001901060fd800c807f016458f403d83b2020a01dc27d010500e614b8056806f206c019402f82e62c9a016c0fb09b100ae11b80e2804f040c0d24025800a0e62008c0290021006600c8212801735ec58f81511a86002a00dcd7b163e05446a18272803304cc006c00d005a26ec4e989d113aa00ac59480271cbe00642908e4b1b7a06ec58f8d7b02a2350c22b8a7d039e2c746988031163632fc6548a650e0a01643618037078a006c09d8717019a013a00dc0370032148472580271cbe006c6de8d7b163e05446a18273001a00b422b807d0d6a26dc46489d113a6073c6988a65163a32fc0dd8b1b0e0a32a402c86c30f6a06cc2f989bb14fa00c40128833086a00ac594842d1e5a2a744ea8f411dba00e4006802d137600ac59489d50036006458f815108ae2c7453e8031006e0f142908e4b004e397c6de8d7b1a8609cc03e86b5136e23244e889d3039e34c45328cbf03762c6c3828ca900b21b0c3da81b30be610b47968f411dba033401740398e2e0dc401d817f0356076410d83810e7605b40478e9d0a8a0c5c04a4037805a2a845518638805f3ac406b8167007100b60068666805700345104027804e27140154027805a009c590800d03762ca4017866708ae29f44e889d3163a00c458d8055163e073c077402f801a03d2016c9d5005700343334027801a) (q (ReplayFast.packedGroup 6 0x2394593853d104a04c42f285e900462ca40f883a303ca1d440274017802e154200ac00100520a3c4208b10801b3b74000c0011645002e00580af1641002e58f8b21002a00a4001800b163a2c8c0008b2101f60a3c1b88035163602d41c581d7031e14b441282ed004e004c1d684df08b600340f188cc802b006c00a8b2680172c841f98b1e800b3a7433c817f0fe204fc071803b1c950006014800b00020012014c029163d002e0058064805f002c19d402d801612fa015c00b0161009e0058096804b002c03740238016107a010c00b105500660058120802f002c4ae401580161bc2009c00b155500460958b18801f05446a186b5032632fa006c45b15c20514135400b8066002c05a8b1a8017002c58f8b2314422ca41d28003000a002400d82eb00660dc4330850d0a0e0f0c07a83c1163a297c26b88b1008600345908054801b2c8c3f484f10436011a005cb1b006e000c58f40058016001458f40098012115c58e400b803600fc46f895d163d00260068b1b164e006c46b8b1f12ba20844e881cf0121001e6de82b90022392a001c00300421f8a001c00d000e199c58d8003164e0e8c017400390662c8c0068a7d000e292c52c866700462c84225801500620f3c014800906e2000c59381f7005e262c24a803d1566004c1f084c50049001e0a88d43001a01340ea802300f636f44db80f11b262c84225801514fa00c4796883300123b7400185210052397c4ea89c50aa2274c4e88b2919522c6c65f89770e0a05745938eb10d6e28cc00b8381000e003459180290006002458d8b27001600a4001800913a62c6c59380b5138a2ca42a889d500462c841b8801511ae20941f1822300360dac0948443044e0cc420c890c801726440fb80b5138a2ca4216855113aa008c59083cf10663b741f087ad14b20ab429e8435001e089c33984430031001e07986a903c215cc0f780250016115c02f852f1a62208c0038678804b024405a8371044e00e401282e9066e22740f181110e75009605a83710ce60dac312833111f9008e0a8800d1646112c00a8a7d006200a41b8800301f61f243f1851f0fd2270410d802313aa27144e989d116522c6c23680911146252c39a8b270136137c5c0863907c601d4477822307d620940f6801b0dae0a54221870103bd008e591800d0fd21f2415680090052270407d8a7d079e20cc1b88667036a06b44368ab30e7a23ac34e85af0a920f844548b270ade0f8a004c00d1646002401f802480130054004801a802f05540b3852f002d001e0148b1b0e0a32fc6548dbd004e35ec02c4003801a29f4419802d00820544006844b085a005453e80311a8601343598f2d1b7a14840148e5f00061f8c30f8547137e32a4698821b03520dc40038edd005627147a08b1b197e012c38288a30122252c02e85f3013626dc1ec8d7b009205440068b230896005453e8031000626fc2a3821b0fc6148c0158b1b1146024404d83d9029200a41b8894b17020fac26f846d0e6a27444e989c5055a0f3c2268441164e07dc0118b2303ee20cc53e8015005207bc0b0823b0afa131401c4023848e1b5c0f680f302b20cdc11d83e1080a022401180a48093002c10583191c9606144648d55038e2c9c3618eb100890106593802f90662c8c59489c5033a296443b83cf03ee027440b83f50e4e2654486402d888e29ca015c015000626fc01483710a8e086c30f87e314fa112c0188667089e2254593898b12962c6a003c8331646002401f863c800700a458d80b502a2350c006804d03aa2c8c3e4807b1b7a26dc078802916361c1465f8d930fa2005453e844b085a0f3c79688330a42397c0108ca902ba1d5c35b8a3300562c8c58d8015000e2c9c220802116462c6c3e48b210fa2005453e800d00620f3c01483710a12143c0488003116e22d428a8495138a274c00c857b124a1eb4451822b013620941f1835b02522064486400396462c6c00a809100520dc43e48b21089620cc53e86a90ae600e400185af0252041417682e9045d000e53e88330d5215cc014837116462c6c3e48b21002a19bc1fe8819081a0d6c2148003066100ae00584570c7a28840288d31007e3d0476e8b2700460f8435486e11aae3ac427f899d008900660068b23164e05441e788b50fa222dc28a8495146e271401483711dba1f2400a8dbd009a350c65f8b1b0e0a008465487571b26057435b8b21089610b453e80310f2a00645918b2702a20f3c45a87d1116e145424a89c51e8228dc7588d43009a07543e4807b1b7a26dc078844b1e5a14840148e5f025220941158aab042a014448e88631d3a3b2472585a9083a1b0c33c838100550066007828d06620f641ad8149103215f44868161048d003e0068b23164e05441e788b50fa222dc28a8495138a3d04419865b11661dbc75887c9002a36f40268d43197e00a458d870519521d5c6c9815d0d6e075403d89b701e2112c79685211cbe2094115821500a2218c74e8e4b0b5206043618381005e265c4118ebb003235ec007402b932e208c4c1801880432c8c3e8800d079e20cc01486a50aa2124c304861110ee2c9c24a802100ce2c8a010cab30a2a0f844ca857107ee037200acb1d002a0fc200fc457163900560068b1d038a2c9c0148b1b0e0a32fc58e815108ae2c8c6a18d2f04860f4454681d50d4e06a40a68dbd136e) (ReplayFast.packedGroup 3 0x2094007802d03e10066005810d00420064101400f801600a41b88b1b016a079439a8887163a08d430f4009805200340058cbf0b8e005c65480770d4e050458d870500aa006c510800916523d040118f2d134e026c593802f001e002c017801b144204343ef84f300422c7a007c1e50a42096c06a8b1f1af6009c6a180070056003c72580111b7a364c09789b70cbe1b140508eb102d2011422b801f024a34c402c402f94422ca400d810d13da2c7a013c001005209ec10c8902802f005c11a87e2804704340178b1e802f00a40058b1f163602d42d98023021a005a011c0010052002c3d58b1b00aa006c1b8818f051e))) (q (ReplayFast.packedGroup 2 0x3c21d88f7038e2c9c05080191d3a063c0ca88251b26042c2e0817500c20074016800b001a23dc6de8151021617044128e9d1d62104c21d842d1a863d043ef84f30962004c31c8f2d0ea2001411483811a5e208c7258901027e0b04012839d0d71003e01480010016002400b8b1f16360e2c02a818f164e) (q (ReplayFast.packedGroup 1 0x2ca40008029163600240c78825005a2c9a002c00b005200040048b1f02a2005c6548077197e171c3538d7b0d6a36f44db8d43002205040038b1b0e0a) (ReplayFast.packedGroup 0 0xb1f00062c8c593800900020e8c59489d516362b7c00a4001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808000000a000000484004000000000000020086000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808000000a000000484004000000000000020086000000410000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808000000a000000484004000000000000020086000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 85, 86, 91, 101, 158, 170, 175, 178, 205, 207, 235, 243, 250] 0x40808000000a000000484004000000000000020086000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
