import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x123896)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb4561234)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xeb5cf252)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e895)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdfdb824c)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc4d82302)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12e82c)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21a433829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x11e23445883) (leaf 0x141852))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12581a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7)) (.fork (leaf 0x1b62744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3282d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x102139) (leaf 0x1be35c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16626c49883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1288a0)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x121812)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16629451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xff5f725e)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd65a5348)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c434851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb8569236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee5d5254)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2dc578a7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe2dbe24e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023e440879)) (.fork (leaf 0x1131ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6785f)) (.fork (leaf 0xf21d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc157b2f4)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x72064)) (.fork (leaf 0x17a2844e89b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3746d89b)) (.fork (leaf 0x10616d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc8250)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x122894)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xea1941a825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd260)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023c4778ed)) (.fork (leaf 0x12622c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd55a3246)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb6565234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xed5d3254)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c4b857)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c4e89b)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12223c46889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe0dba24c)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc33857) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x133836))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15626c45883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdbdb035e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbf57723a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23644c859)) (.fork (leaf 0xda1ac2682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1141f7)) (.fork (leaf 0x16a2744a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe6dc6250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xce595242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1422741081d)) (.fork (leaf 0x1c62ac51883) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1005f93f0)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x19224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xba56d236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e478881)) (.fork (leaf 0x1b22844c889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b8a6)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21b43584d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x105145) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1422744c821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12f8ae)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61bc3686b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3344e88d)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12689c)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ea1d439865) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc357f23c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf7de825a)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb255d2b8)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe95cb252)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd1d9c336)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff260)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c23827) (leaf 0x105603262))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2bc53827) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de33c5786f)) (.fork (leaf 0x2022043e861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd4da2246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb5563234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10ea1b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12a8a4)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c63857)) (.fork (leaf 0xf61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1722dc4c897)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe05b924c)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21dc39857) (leaf 0x13c848))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11f88e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfadee25c)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235462895)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xd219c32863)) (.fork (leaf 0x1762b4558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15623445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdb5af24a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe65c5250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xcd593242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c629c51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219422825) (leaf 0xffdf825e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10114b) (leaf 0x124898)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb956b236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeedd63aa)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1dc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e899) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10d1df)) (.fork (leaf 0xfa1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11e88c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12d8aa)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63746d89b)) (.fork (leaf 0xe21bc3584f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb155b2b4)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x129822)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021f43a83d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd159b244)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe260)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023c4778b1)) (.fork (leaf 0x18622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11b806)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1722644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xeddd4254)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12789e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc33857) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc758730c)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1101d9)) (.fork (leaf 0xda1942682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe75c7250)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1308b0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x720d412815) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf0dda256)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b435865) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668c5)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe45c124e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43b875) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcb58f240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xfedf625e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1b43582b) (leaf 0x134838))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de33c5788f)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d432835) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc3d802fe)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f636c698cb)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb355f2bc)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10f195) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xea5cd252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153876))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x103e00260)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0xee1bc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x2022043e879) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd45a1246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb4d62234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12a824)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c4b857)) (.fork (leaf 0xde1ac2582b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3545a895)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdfdb836e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11f80e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x13a2544681d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12e8ac)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45582b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63dc79873)) (.fork (leaf 0x13623445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12589a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbdd742e6)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10815d) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1da1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe5dc4250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x121892)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c629451883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xff5f73ec)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xda19426845)) (.fork (leaf 0x1d22a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x18628c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x124818)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x139842))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb8d6a236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc78881)) (.fork (leaf 0x1722644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d53a8)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224446889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe2dbe37a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142854))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1d439865) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e80c)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x79072)) (.fork (leaf 0x1422744d81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12d82a)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc838e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021f43a86d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd0d9a244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd3f8)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469853)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x14622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd55a3344)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x108a0f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb6d66234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xed5d33a4)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe0dba372)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239471865)) (.fork (leaf 0xfe1dc39857) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758723e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 10 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 17 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1b43282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc638a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xced96242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x130830)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63d479873)) (.fork (leaf 0x15226444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf05d9256)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba354668c5)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3545a875)) (.fork (leaf 0x340580a012223846010) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc037e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x106a0b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x107145) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xfe5f525e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3646b857)) (.fork (leaf 0xde1b43584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3345688d)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf85e925a)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb2d5e2ba)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe9dcc252)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3946686d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1035ff3fc)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xea1cc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x114a27)) (.fork (leaf 0x2022043c861) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd4da2342)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb5d64234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x110a1f)) (.fork (leaf 0x110197) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xecdd2254)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xd618c2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee35c5b897)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe05b9370)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc658523e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 10 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b45588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19623445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdbdb024a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125643274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11d88a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5602c)) (.fork (leaf 0x1b62744d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43582d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be36c678cb)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe65c5388)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1662ac51883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xffdf83ee)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3d479873)) (.fork (leaf 0x15224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb9d6c236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f478881)) (.fork (leaf 0x1722844c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12b826)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b435865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf37c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da39452865)) (.fork (leaf 0xee19c2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x102145) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e899) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12f82e)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12681c)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2744d895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xf75e725a)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0x13783e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb1d5c2b6)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1298a2)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe3fa)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a452889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c4768d1)) (.fork (leaf 0x14624c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c436869) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb7d68236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1b22644b889) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeddd43a6)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc7d8830e)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfc5f125c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023c440871)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63cc69873)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdcdb224a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439865) (leaf 0x126645488))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x6d05a)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf55e3258)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2744c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c738c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x122814)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x101dfc260)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1922a444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd9dac248)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61cc31833) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbcd722e2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x85)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf15db256)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x128820)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43b839) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcbd9031e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227448821) (leaf 0x150870))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xfedf63ea)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c63897)) (.fork (leaf 0xf61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x17a2d44e895)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2b44680d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdf5b736c)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744a81d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf95eb25a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f636c6589b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xeadce252)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3345686d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x123816)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x103e003fe)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf64d3864d14a6192a193c8f911fe0bf44d843238eb6251c46d4181830226b218fc40d142e103a18cc9af102622ac4454315903606d2189c9ab061628541a6430b86a226aa182c6a513650c060e684e28297052c2ff89b085ff0acc14742fd8776113a17dc305060206ca17cc9b107de0fdc0398419036d0af618482bc85ef11fc240866085eb269c29b86710ca90bce4b286d085e3253449a42dd934a0a6404680de85b70a640fa828a85af07a414741bd837a26a216ac973128a23f44c442cd8fba1f5c0dc42c9877a12b2163c3cb099e128a162c8a7115a26fa160c85105810b0e44a888f137d06060c0882f058321540dc42bd860e06ca15cc103020a06da155c95b129a12a2151c4d109450a86251829f86f20ddc0d9429d8fa226aa0c0c9ad10560604417421b935e1ff410d429b86ae0d740db42979c4e38da0f3c1e7193d0a560f38c9c8527079c64d428183ce326213fc1e7192d07660ec8bb084f707645d7427983b22eb213ac1d9175509c60ec8ba883bb07745d1426d83ba2e82133c1dd173d09960ee8b9c84c707745cd41df83be2e02128c1df16fd09360ef8b7c8497077c5bd424383be2de2119c211163908c61088b1a845b084458c422b84222c5a114c11915ed080e1018ae6844f080c572420b84162b6210ac20b15ad0786564821503c22aea112c215156d05764d0815c809b26740264223913226ba110c9af1106299c443421f875603d210ec30308a5086e4558880843326a43358a3d0cd1085e4d5847d05da0d22106c66d0bee194a0f7c0670365079e64980011929078e0dd89a8804b03d401280fa83bf2dd40e18b7683bb2e5c5cc815b8c0a056c4d441db97662ed40c9c193134e188c4d441d9974a071c5d3400b80162d345ae400b842e07741088b1f03ca2c441068afd04062bb40f781db03be078c0f381d9001638d47198a7c8017002c54541d983b22a620f3c1e71545078e0f18ab083bf077c56041db83b62b420f7c1ef15bd077610881e50232080c1058b33166a2c845918b1d161a2c3c57f8af915ce2b6410c81e103ba2ae455d8ab51552046c5534219959203c4561421796922ce210ac215154a06fc553421583ba2aa2108cb13038a2c520f2c119041a2bea08cc211042a07940f081dd15962b345628ab915762ad45548119154d08561058ada8423080c574420d841a082c0f78adc841b080c575420b95a6000c56a420395c2070457141ef83b6079456741db83be076c55f41df83c6077c55741e383ce078c55041e783ce07bc7198e3114f507be0058a8883cf076454b41e583b6078455e41db83be076c55641df83c6077c54f41e383c607947188e2f14f107960058a8683c7076454a41e183b6077455541db83be076c54e41df83be07847178e2d14ed07860058a8483bf076454941dd83b62a6c0ee81df1c5638a453941df80162a020eec1d9151d076e0ed81dd1c5a38ac53a41dd80162a0a0edca9103b32684546400b933a29fa004c009146a002a0e7c0091466002a0e6c0091462002a0e5c009145e002a0e4c0091446002a003c0091422002a002c005139e001a0e3c005139a001a0e2c0051396001a001c0051392001a000c001138e000a0e1c001138a000a0e0c0011386000a0dfc0011382000a0dcc9a3133e26ea0dbc9a1133a26e20dac99f134626da0d9c99d134226d20d8c00b133600220d7c00b133200220d5c00b132e00220d4c00b132a00220d3c00b132600220d2c98f0015068e4b7800a83432434005419f9216002a0cec8bd0015066e45d800a831f22e4005418b916e002a0c4c777000d061e3ba8006830b1dcc00341838ee2001a0c0c76f000d05fe3b5800682fb1d94003417b8e82000a0bcc619000d05de30b800682eb185400341738c26001a0b8c60d000d05be305800682db1824003416b8bce000a0b4c5e50005059e2cd800682cb165400341638b26001a0acc58f000d05262c68006828f162400341438ac2000a0a0c55f000504f62ae80028277156400341358aaa001a098c553000d04be2a88006825b1534003412b8a96001a094c5290005046e2918002823314840014117800e147c0024115800e14740024113800e146c002410f800e145c002410d800e145400240d78006144c00040d58006144400040d38006143c00040d18006143400040c98006142c00040bf8006142400040b58012141c00540b38012141400540b18012140c00540af89fa0022056c4f3001102ae26f80088153137400440a789220022052c48f0011028e1da800881330bfc002409385fa0012045c2fb0009021e17c8004810b0bdc002408385e60012040c2f1000901fe163800080fb0b04000407b857a002203bc175000901d60b9800480e705bc002407182da0012037c169000901b60b3800480d70594002406982c60012033c1310001012e0968000809304a40004047816a0012021c0b1000901060578004807b02b4002403b8156001201cc0a9000900de053800480630294002402f81460012016c081000100ae03b8004805301d4002402780d60012012c0690009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x355c27c8524887b07042b3856282ff26b442c817e811307040468088876f13342914001800214221c3c1c308790b2e00082cf077e0b2a1bdc001070d002600483b6841b08344d342a393660dec15142d785320b5a2d7c9b31292230449a42c7858e26ca1c2c38b13be0e122d6c28713fa0a2a201c40301f90e361c689aa816f071405b45a78cca26a22d2c66b135112a625489b28947128c4d945a3800e1cea2d0c6671351167e33489a88b3b19544d3459b80021d1a0e5c1cb1221166646e89b089ef073c27b40df81be26922cbc8311359165641689ac82bb056c0ae459380020b2a2c8c82f1359156e001855a8b1f072445f458d8faa26aa2c5c7cf1355162644589ae8b0f220c4d74585910a26ba1f7c3ef136115f60e18132877307241dc457b838e186a2bcc1c10111038e07189a481b7036c4d240dd81ba2692070c0e1134915de0df80328aeb22244d743f787ee26c21f9c3f313610fc61f889b087eb0fd44d84079800601e22b8c1c30bd90afe00382be86970d2c4d5456f8ca2269a2b5c653134d15a632689a68acb23844d84561839e26221a9c35313550d261a489aa8abf24dc4d9455d927626ca2acc9331365155e46c89b08aab24f44d9453f927226ca280c9351365129625289b2884b07042b1441f80121402126c41f084a26f2116c53f134d082e126822d16722dac5a68b51167a082c59080cd164508b65a6822c8aa707a415882908aa30c3418781b28a9f26bc4408a65093515365f5867517d90c8e19189b08a970f1c0d94549801213a4280452b837e1df42a2852a8a3b1474563422d845a2d52235c46b1bf5151e2358df88a231444579450d8a1a2c0a2a0c6631351090611e89f1048114f63ad88328a77342c1af8d0c8a7330f43728c3e8a6b355442b8d568a6730f43758c3e8a5f0c44441452d98f20adc63b4529989630f45078c3e8a4f342c3ef8d0c8a4b21744df40d9934a036c4f080d88a470bb42084507859a141c0dc452188a2286c224451f90a6213c4df43b593620b4420c83f2869f15e4118c9a501c6274c06f42298a621e8a108c207040a06ca0f2c3b51365077e1a789aa83bb06fc295414b8296269a0ecc809100a06d208cc0f913be03fa073cd0b06de3432067c9af110a29a4440400b8a3e14840ec81dd04062e540ef82310452002c08c81e504222dc45b98b3901ce2c845af8aef019e2692073caf7161e148c5908b5f01ce2bfa291cb1d16122c6c5988b45169a2d62114c22916562ce45a04231967208c45a28b5b00162dca290c1db177d147e5e98bc084a3076c5de420384a2147c1168b5b040608c45a3451f96de08b45a68b54845b080c5a08b3884170784593420383c208a459641e1845a147c2908203041614740f045218a222bd228fc50d1609147656180631589146e6428007190d14666628005198d145e4d78cd30622335228acd7d075e35ea25cc4b91362373447d8dca8973372c2318dcc88d711ac6fb84b91be911ae23589b28a27385c0e78e188467387c0048e20846308a459882330a1a079458642298462144c28882288a271434584451195de26940488af08a1f32dc1778cb484bb30f412e8c3e8a1b2bfc0508b008a1706e40e281b68a130b9c18682ca82ff1d64419417d936205fc0be88d88a0f1d543d545058dc21b7c16645038fc21f940dc43bd877a107420544ff935219940b6813b037113f64d684fb14d620c227dc829135905b64d4848f02da199227ccd551aae21944d644f5936624cc535893a843b11f410e44b9897212ee25d89b0894f129c4d944f393560a6c0db8057062513b6176840689c7193c4d344e193560eac26fc05d0691137640589ae8977252c25d89b283db07ac0f681b287b3116423289bc80cb0ae40db804501c9018e03280631351030e20c841b036d030606080c303650f5e1ec83d7036513563f687f70371132e4d6875b1126201c4a384ae86231e1c18889aa898f26b44178a5f106112ce0368077081912be41589ac8957236c4d8449b910e26ba123c247036d124e4308867037112464d788891496222a11dc23b13b208fa247c661135112361728419091710444f9840a891322a445789be80cb01942a389aa890f0b941ca838288f31a3434489be87cb1a2c34889be837726a44d583e5090606f41a481bb010601ac0db4315903a0c5223bc77f036911b64d7881b0efe220a235cdf51bee253c4d644698dda1b9c4df445b88fa116a233c6f1137d0d361a689aa88c32fc46034249987a092461f445b85da0d52220c3cb08fa112221fc833135910f62f985ec88731124513844c874711f41d144339bbe072c6f0442994120a1a211c1b90eaa20ca209c73701f110261de89b0880b257c4b183408807277407c4035806a2692200cd2f1a810ffe6c281c91b0d0f8e70083e287fb0acc07c43fb8796128a1f2c9ab09060d320e6c1cd1c150f8e0e68e08876f25e44c843b58956281c25143b18512281414243a3877611220dec9a9090606f21d0c66f0ce626fa1cccdb3083a36d21c6c7d5147a1f4a0e6ce05039a381a1c3c77f10361d243a3437f8d5a1aac0da434790320d1a1adc7db11ea1e920d1c3450da2068c4b189be86b31aa435381b4863326bc3bd831886a308041424347902e06d21a2c6db14ae1b4a1a1c66114a6198a1a0c7d90fb626fa19fc7550f41)) (q (ReplayFast.packedGroup 6 0x26b2366c19105660ec2231c8fb08c51b264d388f90bfa0cf2231c46313611b1e174859286870d0c4d4416f82de1502360c0c3063d0c0626483008d7b26a433686010b491ae64d4866d0c020862328c2cd0ca11ad616681b90eae1eaa093c1270f550d961b281b6841b269c33685f7041a28ec2ce46b388ae26f2356c66d03711aae3a5859a83ab2fac0ea8bec8d3f053c20d831e8d3b30f43778c3e8d1b15345ec851283c32ce40f04297845a036a10ac297045a0852344cce919fd1a1e5f5868717d91a0e6d988ef1b6919ee6aa839b1aad102e2058a15081d19e66ce8da88cef1bcc0dc466b97d61a0c5f64669982a3072333c4b70959199615982888cc7051c36d4493987a1bcc61f41679aaa124c6ab414782b2051c2c8416382ce058c2c846618dae05bc368465f887e0594257465d8e9e166a0ffc2a9056a105a0fec1fd03fe06ca32dc1f103e606ca2c5c9ab0b16298414e46599ae2182c6b9464199421d746514417882e190232ac5810371194e3aa87ab030a10fa328c1b90a0e1d54093ca3b0f5104865b08b5f0242049c0db464f8ae206d2326c2eb0915192e69e813b9a9a3572096c13b025a1692324cd5d1ad1163623e845286a30ac41a8456993560b340dc87610b1904be2b4812f0ad5191652684e28c8310544de463f8dc206e231ec61d0c4206d231dcc1d186118de3d28a5b0f4d18d62b9883482e712ac0b985648c67180436f86d88c631d6c098c7a302621eaa211c9ad03020b042b984228c5f0644224462d8322120c22444c1935a06e416085730b2d12ee26084ba8c5726b42b986148bf717ec47785568c4b1c4c311c61f0e1d186e240844c8c0b0b3437686048c3318ac31481b483bb14c40ee461787820efc0d9456d935a15b44ac8615935a1d6c2f646138ea2166a308c3d107760f2c4d889490a01152e1e2854a8c1f0bac2c943d587aa0f4c0d9460d807e06542bb460b914a26b2304c8931359181e46088c3036918161a086e7059917fe46085ef8ec6166a2f6c9ad112612ba2f5c45f0776087216ac417099210420e7c89b039e1c9416a45e988be0c0c22744d789ae055c20345bd836e030c0a6840c8a1f143c6a545b99a6a352a2dbcd351a8d16d66888d268b6708ac67d45b199ca33ea28dcce51a01145e28d85168acf310c62b456398863172296c4b91859147660c8c2c8a333064619427184e2301a28acbc717c5076e0ed8bdc8a272f1c5ee450f8a1e16e469b450f84fe16dc694427f84ce14b468942678456146467e422b8a1e08ac133827f1951143e2878ce68457142c11585b518dd142e27885b318b113c626d85b11889136e25c8567185d12e625c8563183512e6138851d181109c6131827117e5098e0ed826317bd076e12181db179100ce007800d037e017417d803286eb0ebc459437386ea1f8c3f383730a150ece39281cf114223f44ab898885b326143fd404f8766013a130c4db05b10896278826083c307845a882250a262d9a121c1e1048612e45a9446b8a2a11aa219c4330b79179e28a85bc8bcb36bc6df45e39b6236f22f0cdaf1b79177e6cb8da48bbb365c6d145db9ada0a522eccd511ac5175e6a98d608bab35446b045d39a5e350a2e8cd071a39173e6848d1c8b9b341c68f45cb9a12347a2e4c28119e1079e63181e68b8f31940f345c59876313a2e1cc39189d170661d8c5084f73044612400b80162ffa0f0c27b03c22ca213dcb25167d08ce707823284db383411942519c1e384a113ce0d1c25080e1018be68017080c0058be88417089c5e542038b82094413d826d0416080c5c945c1844e2f422dfc227179908ce7088232839b380c0e6446b9be611aa2decdf108d5151e6f785468b7737b42a344339b9210ca28acdc7086514466e285108a1b370c28642959af20a52149cd7705250ffe6ba83ff0a2a35fa1ffc3ff1b1116e669285b79a1e14b667c85198a1e338a140ccb1050109e6656827884eb32ac13a4517994e099a287c27f0a2e1464652850f1971146628c8cc88a2f145c66b41e798ea079a132cc7304c9092e638824a8a3731b4115427f8b6a09fc28d8c6b0a5a31ea28dc51b191116d662a85b3988216c66158567982e158e602851d97de09c65ed826383b62f12121cb650449076e28981db04e2098c5c38b630485076e0ed8bb68a272d3c25ccb251675085655a8214852f2acc10a4233852e08cc2898e1c846708cc7124297852e12e42898e1a897308cc71144338866377425c8dd2886710cc6f345118a22376c25c8dd08a2310cc6f2450d8a1a376425c8dce8a1b10cc6f14295852a14546c1429587fe3632149c2930a2a3602149c3ff1b150a0614082930a1e3302149c51919a10a0628b8cde84f309e4140850f197d0a0628c8cce84f3145c66e427584ea09e42878cbc84f3146466642758a2e336a133c26704ea143c65d42758a32332a133c51719b1079e0f382670a5a320a133c51b1921099614a82650a5a3202132c51b191d092e149824b0a5a31fa125c51b191908ae140822b0a5a31f2115c51b1915089e113827904162e34133422783b62eea112c22504ea09941258b88844b076c5dc4215845614342888227042a089428e45259baa12046eb4509918617d434e8570854326cc26682a083df26cc26882a082a726042268453033207ba099c1c3031a054c09944f99aaa) (q (ReplayFast.packedGroup 6 0x1f2e1cf87ca8c8331a40dd8c6684071904101886b17c1080e1018bf890d72fac5f68bd914062f5a327cd231a4213744d6416b8c0e193a0a1c14302d606d2434c6090f5516361e5858c90cb00ec020802f016d10a6214828890c70ffc42ecd591ab614d46a285b690af0a640608286909b269c33685f90ad5210e4d68807135d1fd640387f4903b30f412b8c3e851b0a1c4f3828c902f26c43fac9470aa917164d984b70dad17062e285c1187a30fc61a8a0f18511e9e27583d709451d26449880711191a0614c81f5052115564d9850114ae15522efc4ef12fe0a1a2eecd0b0fea34322edc5db0bbd0a5614a85de84eb0a542ee424b849609d2320c20317f5177e3a485de85031d246d0427984f219041408cf28cfb09e467744f984f233b2149cd6b05250a9e4d681670d0219f427c41bb854e2692015c02b03751dde00a881c847f0f6c1ef823e86ff29641bf421581aa0852221c2990cb60a2a138c8070f4d019e033844304e11c9e39389ae8bff205c2ff460d86121832363c30d0d8d1c0e40d87768a5714c429545918b2226b2142c1f703261c0c14242d38e8e2674169468b8d162fb228ac5bf0a292106277853e81f7025407d40f781fa279c07b4839929a14fa41bc3cd079e06ca41ac69b0a0120ce1e783d1079a0eec1e581b3136226cc0df894706b2157a3d3c97f0f4d20c64a389b2905f181c2af482d935e0c44449857490570af4414c45f08951b1e1e686c6904f35a414945f58c061a542fa481d87aa1b1a2fac5f50ae1168633885a0826b017407e412b826a04ac2d240c7818e032c0d9481981f6275407e480b8bb61772402c805101626f207fc0fb13ae03fa017c02f006e08f23a5c9a5011e08c2356cd5907ff1d2c6b383fe8a5f224c29743e597d60f945f641d797d6075c5f6404380c20ff2020c041008e08f201dc03b008608f2351c6710d591a8635186a1036904465b0811116bd20464a98560901f3534324c6490525202e68587f71a1920166868d0b06d2200e29389aa8ff7342c50f8d0c86db0da41b689bc8fef1f7c1b689aa8fe70eac03080fc8fdf202c4d644778f0211da36bc9b3094a288425444178dae294436a4125856203ea08fc417023e0494061423f818600f611c803d047d1fb661485391862311a121c9a51672090a123c245048d1fae4d885f909551fa62c186a905e51f96408881503691f8661e8c3f0a661bd44df47d383320034184803f0fa51f560838109049a0ae2359c45d0d6514a66268529185230c2236c9af1126201c393846d03691c964d788070e491f4e0d980c10aed1f461d780248d3b1a7424981b88a5718842954579818e15e23e7c28318a515e604d85788f9b02e405d81b28f970e744de47c58e92367a38bc71711ee15821bfc9af08da161c3c0837e8bd3120c2f447c388fe101a207c47f081d1ef62d585a9036917b604885ec8f7703d44f080f68f671a942ccc965127d06f62cc89b0805726ac4d4805909060d3401581bc8807015c20147b1935a051c21e4091812226923d4c6e7000606da3d3c69b129a24fa2ccc599149e15923d2c003072a06da3cdc05701f91e3e0aa84068f1b01140704787827e08e23bec9ad0ea6251c21f47779182184a3bac13f07dd184e3bf86128ee7064c227436b86d626f23b8c045036d1b8e4d881b50c0e1b8a3b7c2b70db10afe08382be8edb04144d2437b8ebe0dea018c0f9006203d218ac5ab06291dae4d585271a291da63d58131030a06e23b3c103012e03ea038c23900e208f23b2c107021226f209bc137029b05342be4761813206da38cc4ef09d61402121c6e50485196644f83af0b1114960e381b884e3012c20342158c0e184a0edc71917ae085459c81db1352118437c827088d7149423545db8cb2176a286c5250a190ffe32c83fe8b7f1c642df45178c82145a115c7190c8208541158d0084eb190413a44f18e3208542788c5c84f3190413c45c98c821722105c7190415080e38c820284cf1c64320821504cd16ce10a87190c8216ca296c719042a14b226dc719042a136a13fc2150e32190413f8d268ebb085438c81da8a171c6410a850a8e9b085438c84f118ad1c7638c821504e1098e38c821504c5090e38c82150485078638c821503c112e638c8215097230ca13dc00b04f5143e38c8641042a143a2f3c5250bcd10ce29284328a23149428845df8e3a177a2eec71d0bb90a4e32c8292852b19646b782948e971c746c947498e3a36523a3c75d1359055e0ab857c8e8b0ac416b474385d60e02257c9ad036a1cf43a784ae8e83065c0cc81b28e7f113c4ff84528b23165452d85908e7b203440781b48e77269c2ce8a4f09c50dce68583731a190e5e61e825b187d0e3e1c78397137916b614c85ac8e7336cc3738db48e6f0ac405e828a8e67085438c826308c209c42a68bd8889b112c514844c8e570a6c17183528e53024425747278f021c96449858681c3269406e89d901c11c8e29d8cff19c233a2345cbeb0d16269a390c6d314aa1b4238ac7790efa06d2005c71917821c54005471d9b1e0f446c847199706052c5c246418c8226b238ac20b04051be62a68bc28de70bb4376c47d080d1bae4d6857310ce13ea029c053006a15da373c8ef11da06e22fdc5fb13611b965b0810b16bd1b8e3a884aa8dbb04f408d81b4818b03142c346538ca6) (ReplayFast.packedGroup 6 0x1ea46da43d58026003c1ea419d90b2066c42d819d117d034e06b86a701a5171e008800f0fa509e62e3827883cf079c13c45c98b8e1722128c1e70b9107360e68250844f073411345d3925e174a499c92f1a7d24c64978d3c8407080c499426598c2099243fcbf71261167e10c859e8f4f1e9c4d945918b2226b2430c86113591ffe43f89ac8bdf1ffc2f7477780221dda3fac7f5136508560688214806702ec01948a38172228a20fc047083d050e094814281f31d9407c89bc8807041420141fb83f61d3604682388a2f1d3428b4435886a36ca4cdc7310d261c3a324cc470ac513c66a78648849713c4125499988c214624cbc223098d192e497864b104d24d668b8934932b33a44c549938a72311a1b8c371036d223e023838287030eac1c048618eaa21844684867935e223c45485888b2315cc43385908f271e4c32f49918a86156a4c7c1c701cd26361408daa8ff725ec0db476b926a1fec3b5498b99fe25ba4c4c9190492311a2e2c5c51365048e091811e930f317c1324889871e0e0a292cdb3111236d21cdc39b0a491d0e26681b3053e1d0a4c2cbf5126119ae335869c85f70bec4b84981896212b21c0c379070125ee04b839b070525c614f8777036525be68a893492db023c11b443d8afe10f24b5c9af11261ef411049698a2611824b3c1f903f606ca188c311135d1d1605e87448703026c1c04435886a36d24b0c461183d2576230851c92b7342c68685dd0fe226fa2a3cd551aae19ec29243e38a8e0f8a4abcceb19fd1496433852492a735244a7cd15126a34e24a5c175000a1a7248ccc1f18521fb46188918928b3524356476198b6092a285c461183e30c21c5c38b00721d8221bc50b0a2d10d621a8437036d24764d487310d7121fe3ad89470cbd1dd66d9891d1b69183643f89a8841f083c10983ee89ef025c40c42ad80b602ec30640f9855a03e2000c001036500ce01f8032854b0a941cf84f68aa702f414c85528b6b26c425b87748b6716cc13385b5127b14ec67046e1896212a2331c6e10cc524ee2d885b492731a5434b81b4926f21542c848359366253441a46ab8ebe1aaa47dc6a70ae3180c2b843f387e626c227dc75b09f5084610884a28bdf1d4c2f748dd8cf606dc1cacd55072a355a446c48911191e9632f82cc8e6735546ab867b0f4a059a12dc7530bfd05d661e825b187d05be0e281b880a305d40b74035806a0142327c5b30b6915d64d787fd115615d2000c29f000116ee2dd83e287ef12ec4a383ee8487237412141db91ba0fdc0ed464187ee237439945b58c9e16d2115c3f711ba190411544f191ba0fdc27845d38c9e174a200c64f080116ce46e83f70b6514b646e83f70a59136e46e83f709b51d7646e875c8a1723741fb850a8e9b23741fb874c8e3b23741fb871c84c7237413141e191ba0782230c3f708c112e61fb88dd097109ee1fb827a80170fdc0058c11184d143e32783f711ba190428741cd91f607321f1c8fb07c524d63278d2a92670fdc606493187ee302a497c64f1a5918fe25d84b70a010146028857684ff1b7c31f426787ee193c46e82670b6a23fc13f492d849230a248ec889038a1b9a48dc9b303ca07e414f49199892305428e4911928e26b2487c3f711ba2f0438e490d84a626f2485c5510745158e2b1824a921326cc4a48834883f026403b81b687530ea420f49078eb62342482c9b3100e20e247fccf50ff633da47dcdfd09b237fa294cc370a51096e12d8257036d17160fa85c487ef30040fb8c0287e70fdc4f883f2917b36dc6a48da91ab222f2478c7c51b551e163c1878503692386161843e8acf159c28b48df91ba2d3437282628fcb06d43f2859a826704fc09948d591aa237659080cd1645236e27c8d0291b3024411c48d78786171246acb4d03c123464d68893087d1656048859487ab0f54176878e876b030c4d882d1076a27c41fb4525872a218429248c98496311c62d48bf8ab606e2250c4a109320a1a45ec3ff1b3922ee4d280e101c6227c39448b9812e06da014c02901ed092e320824a8a2f190428b42658c8209922e3c6410b8d079e32081e684cf190413345b38c8216ca13fc64104fd149629281b68b270b7c2c948b78a96117c22a48b385da0edc0378406916307d414c828c824b027c09245098c0614222ccc8130b311f0e0ad86030f8626a201cc38b00720e022aec4cd09b21572452c9b3129a20042af42f19366201c17848a383f60de404d8088913b26c40a2841b07e9226629a8d448cd3312c29485390cd1225e03081188edf0a24214876e911719ec0b38003018520964d986a512f6258c29f4507859a141c29b86369043059441288210ed12226215842d036d221e44f8587100e26b22d0c9a90a861682442c7310d4206d430186da8d1f2fac3478bec8fcf342c3f38d0c8f5310b43d444f7896a13da441c9af11261dec24840e79a16343407383648b3f16942cf806309020d223f4c2b70fd116762ce8a3b0ad52206388871b137d21fe2a186710b4d21f63378673058921e600281b88f5310ac3d4403b80761d2a376c6ed08fa01bc208416b8cda15ba069c0c901a618742f9860302d50e1e4618386812b025407f41df93560d4c4eb81de90ef342c26a8d0c8af717dc36f866d0af521d64d5848500c20d22439c2b70e620b6a438c9a5053221b64d281030e95)))) (q (q (ReplayFast.packedGroup 6 0x1186188877b0b1a26aa0eac9ad101215b20e8cbeb17da269c2a689a903aa07421fbc1f30b590cee14c81e90e6d0aee11085890f061ef2125cb39134a2d343728516837b2254408410791aa16fc5f089850a2611844978c1509b6092c496856281f31d042a940598a6e1cea021c04306221f0c02c872513660f2c021830f0f860c4402c87251366120c275833a810b23e44f34059935e16a42d58059135e1f0c1e583bb136626c440386a50489016602189af0fc6201c3b483af00c226942d585a9019a0c0c449830f06221f0c02c8483037a1a9404282ed048a0b5407c89a5019a02e404d876d0206041c08480f501860aec2bb40f98aa2070c09f81550f7a1bcc3a784d909a6049c29f83f708ba1ee407c4703813615420dec3af00c216ac2d48893136225d44a3875b11f2181c31887bd037a1fac0938703030e06e43dc82ef038a0d2c1b2814f085a103207cc0f906951f8e0218059061e269404289b28f77040c15c862f86ca0b8c1a54085890602144db462d81860d5e1718410808701844d7804306ae26cc3e187250ef60eac10b42f1828a106c1f8404385e20eec021436f8756085a122c9b3128e0dba021c9a5019a0bc41d5862d04e6139c0218767048910c604680e2848b0414030848307760bb4061869f05aa10441aa82b909a60d8c3b241ed848a07b21b0c85b06c20d9a1b7c6070a010d961b7836486af0bc41e18356885f10bc21887648aef1acc1f9434d8ffa267a12bc14504ae08da041c34d01060d221b5c0bb0aed0d5e275862c85e326c4317836b06ae0f4417843578756120c03087c3134a0bb41aa835706ba26cc3528947135e201c29f84d905661bb445c87ba8c5f13ac31742e186ae0b82317c3cb0c5d1f7e20085d48c5f120c31744e58de206e2152c4e50549033e1d780ce86d726c43ad848300c20eac17687df135d0d9e61e8c3f04ba05d4129836706d5158638d85608f8726bc4bf89b307961f0a136c57304d91f0e4d7897f0fc6120c3e1830f06751f0e3f184830c5d0b86170835286770cec4d947739306272a19dc08513890ce63fe895110a6241a195c33906760362194c329065603623b4c9af0622224c24846d38ce215ba23cc81f1046049a238c94d08450e1e3ad894713ce1da429886070fd50c8e429847880b3120c3a38471136601641888303135e25fc40388930e4a124409389a5019a16ac2d483af0f7201843f3808113620bb41dd869f06960ae41b788b90fe50166238805907a20bc41dd89b085e326bc4d9897f0fe90a0e47c85fd0645091e4d9869b12fe0bc20f6c2470da606da0c6c1b303da04ca02cc9af090601643b9874705da01841d58355064a1f7a040c9b3128e275202cc7c309060eac030808108e222843a382ed135e269402c80610756085c4d782ed13661a944a383870fea23044b5405993621a7c4f982b9017206343ef82ad00b222dc04b82830fe51f0e23889b3100e26ba1c3c387118615743e14975936223e42f988c30645228623889b312fe26ba0e8c1d1036d1586450856088f3213c160853708f105de0bb89b0907326cc34d883882ef17e42ab81770cad15864ba89430ac108a63c0822880e701cc11b40ff81420adc07f458b8ffa162a4f9c74700fa0b3c3ef4059836e0a6c02c83548fbf224c3ef47f788ee1da22cbc46308a5065621182c10b2d06360ca818c889f118c22747df86920d543bd87df024d0966198833701c1095612c8255036d1b861e586e086d31a345e040f980c21fdc1b480f89167133445943b982120ee2288cdc10a21103e0a7840e88f311e4271486586920d543bd87df0f550136116804c8da7023c432417982e205e436949f1899a1bca4c1ca691012076423b8228854b1194152468d8a2a2614346887e88e326941eac4eb017a11c2042c4cd07a90206040808506a9025608180948fcf0204042834a8b331a943038598848b09143f3418d831a06ca3f3c145047511c60c882b30d01098613084708fc7260c4d740fb820603ea2e6ccf5135617442e68d0b1a1a1f9c68187e309f21a744f7cc4704c926ee27c89ba87cf0f9c6cd49d99a9233ac4ec49ed934a2ce446f49eb9a32174a2dbcd330b6d27a62b385390a2d256e28b852d0a72159a003c95b000e20124f3c75b0f4527963ad87ac93c723343d149e1935633d4293893a93bf039c0e2887693bb26ac67b853b1315276e32d885693b333fc4a749d58c0e1552119c69d000605d20e6c1cd0465274e04b80fc89a3134414f84ac93a31cc434989c2939f14e42b149cd84ca09e249bc573126d272e32f8769087d014602886d89393356414949c78cfa340a325cd190c95263e4c788769387180436f89c280030f5c000463586420c7406c458b90aa18d22b4c9ab059a15a42a1858a933b291c36d46bb8976251c36b40b98172267213fc0cd10d909b6349827f0d75089e113826c8b3325fc4a38598938b133448d82a093871b6c52386328fdb1fb43b044a5945612924e0c1e10a2526ee68189b99a3224c24cac9951a711b8626186e0933f267c4d749b7914600024dac5b910c5268e04c82e1070526862d487bd0c3214224cfc8ab1105267604d80fc9313015c03c492f982a307428c8988921b353c6ae4517982a136c2b3892d0a2d22fe44988d10b2f290c2cb485b987a30fc12e890c86270a6c18947d39b66) (q (ReplayFast.packedGroup 6 0xf440c8847f0a410aee4d38bd70f7615343728bc104161f6c5198b4d03c2090e4b48a37183e09e4132892f167212e20edc60503b60aec5e0868d04850aee50f8c531466308c0f38987067628d20edc9a7135e073c0ed88f9129217f430f869b0e2625fc39880d3133616ac2d48315091a1ef437188a107861334309875112c6257c17788e3077a10740ad83b7091610444d5821905ee0e843e08891057518164d781db1292181440389ac8c0b13ac277855484e318140f341db947626bc0ed84eb048e26b20edc9a7147626bc5a681e10b7e080c4bf869b136226b43f3883504e218fc1ea83c303ea13643ed81db095a228c5198a3706ee09e43a087369477235451d87451852314c2df82031462079c4c386690d1a2f0251dc9a718a6129c0c88c291782287c1058a2f0fb6079c3348986947307842df4a379846307c2944a35985214e45044a338016308c2e04669984630d433440e585720392518c0bd145e0ac416b4a2f9852002c2e185c10a72305461042e387760b8a4f4c807135d2606240847f091d1316262898089b7136c4f4459d8b3a269a305c60b01bd20661d788188b6b187c4d343c9879216d2162c9af05860b142484a2d912626ba27dc71f0b450a8e40382a2812b02f4158809489c7256427d42f5934e1a8c30f8713041a06e429b82f509c6052c23183ee89db13342764211842226ca1bfc70506fd1b3605e86cc945726ac3bd856894530f4429049dd9b6636d4476842b02de269a3b5c9dd0ed625ba2f8c173139515c60da85f10ae10c962758324926b13ac1e584ac81f313ac07c45b192de24d447f85b0944f159c512c9f90d1e252a511c1990881287e10188d50b7d28760ad89f1879627c2306c8370de516863068a510b4128660dd871305151fae11384ef03990d2667b89ab0b26174449e84f885cf26ac1d5806105ce120c18683488fb726a45eb854d142d181640f89868b9f1ff44d645cb88e611ec4de43d38fd61472014c02906a9005e00b801113660f4c15042e186060b821c5c38b0821076e5a689a50dca076a171c2e30832047a2c9c5cb0b9e23fc681408785be164c04383848a272354289456d853e0e2a233c7db0fb215b423386048203040c04b8100942f2f844c24a1583b2220a311c7310c45284604884ca941f120423f89a90c3e169a506c61f134d282e4d687fd087d282661a8c4a91d7239c47589be8af718042bd498b935633d4293898a92130cb46704685817a269233fcbeb17da19fc34289be82df1a3c0b743a5874a26f21fdc3fb13650d2e4d983fb09ba0d2a3b4c7fd1359121605e89a486971da422041e380ae0d2a0aac9a900c226a40aa848503c51f564d58cf701ce17422c2c58514da161a32bc5fd0cad053605e89a4827304e40a64157827e055a213c8f90aad10863ea8421084e1d9242fc193089115c631e857085fb117c17e403d827e005c4b384b70079203632f843f10be06e21dbc47d07960eda164c4cd05910a6e010802313560c0c14d82e308fa077a1fdc4cd07f5052636c81490da107762988084817f02fc23b81dc8f671544224416f8d0e05bc0e84289856e1cc4144469f88c612042284347868e1eca246c5ab0b52181c4d0881b121109164d9880d0489103e1dd847f0d3e123420782b90233015408c43ad875a1522503c9b3100e0912502c675043121d64d583ab05da21d2395c89313cd1b061dd86c08e2b1cac0db465d8e2a197224fc1f7093d189e14c865b051d127e24f855883bb189c0ee44a7867627fc3a244a5936612942534a0393660f0c27585c494031d543d649fd879e112226bc2ed09ad1fae46a89688c8319044d342f19362227450982f081eb018c15880f48f77080c1058bc088df118c237451f8a3e26b23b9c77313590c8e19189a68edb1eec4d541078eda041a0cac19513591c7638e87ea85770aec4d749c5938a26ca2b6c1a90ad927ee4d7897f0e490b8617089aa86df0dbc4d542f185e226c2370c6e1136504ce1e38132926f24dc4d64907920e26b24cec99d0db1158647e856086730ce44d6468d8d1a269a4fcc01d003207424fbc023003e07424fac22d01b522fe45f89ac82a30b940a882b8804f0d4c013834890bb117c39f429390ba0a4a4f9ca710ab10c963a0844882470c941a9411f882227d4206411d823e048c08e80c293c31a9c15b82b305620bcc30189a885970bac165482393561214030882310e90da61b489a693ab269c30f884c93a7251c3f149cf88c6112a4dbc193089525a65eb89a9134e2f042a68968933f11cc23d87648c5b18b40db499385da1bb217cc9b1036e0b4417c4983934a011408280dc925f264c4974387935a224c4d8894711f2241c3ff838692a30e5c0e8492d8c0e26c2207c1b70186103a470c043110626aa1ffcd5b07fd22e63e681b300b6046245bc1b705360b8c0ef435786ae06da450c9490c0e24fa44ac10313a5147e28f88e090a701bc1c547498ef61d22411ca190695141e3bd8506903f307461b8668902313ac42047f385da00e23f5c8d50b7e2f844c28c1f0972264c08347e7900e26ba3f1c9b312fe201c28047c3934e187c106434d869a26ba2f7c7150bdd1db626d89ce8e6f09942a9891889ef040c27b45ad969a1b943ae4577935e25fc4b5418d8a9606322b6c6e90c09158e67089e0861726ac1a58a1d0615) (ReplayFast.packedGroup 6 0x357a2eccd4d0bb1170e6a68d5e8917122c2e1400b8016170a13dc27b0b85170624585c08fe3002c2e047bb84f617022f3cde90bcd10ce6f484328b7737a42dd46e99bd6179a371cdeb0b75109604884248a9325fc4d94115821a04520d8c9470dc506be23d8548834f06bc0d341a9836206a43f886e908d2135206bc0d501ad174e3dd89a880a70c3c02943c9879226c21e3c5d313610f061d683c682af064c51440d18782055a064c0d1019102fe2d580be8c37064c30d48239046226a1d6c36907591c0e20085d684db3384487421f8216163a08ac11504d906ae674898b1a71055638189af043e24744bf89a7134a06ac0c880bd0566055444b89ac8e070f544d2421f934a0f544d941ab8e2626cc34d81ab0c4505564d5887502aa1c0c10f454989a61522080c3ab00c2040248ec9ad135e247434d89b1029a25fc4038931120a13644d289a70566103c27b83af11c124c61ea89a4925f117c2318506923b280c4d8491b99c226ac67a852713750e2e0db82e50715141e449850692332ce42d647ed91ea122204ec09d0acd05be0b787ec921f33a44c548e5838225c2122c977048921e63dc81268d1f1a1c347887891c72f04289489d936212dc44e82f8913733d44d589c711351dae6758cff0ed522764d884b71139193e293864e91af30fc3778c3c8047008c01080e691ab04340878876822f045408b88769143006400d80e69137149c4dc479d8396239c3ce4897936626bc4bf869b100e07ac2d788c30aed21e643c81d0848b226c12248918c7e0b2243fccff106915fe2bf81b490d716c469c485d8a7227ba41ac96f0b0911c64d6880108e1208e4e38592812b33a404a416f82de2582286c9611331025628c809487c70f8c6e0850c8ef326ac17683ab104517fe3bc85fe83fb07f44d947379362030c39b472393d224fa16bc2d70741164e4dc87230b25203612488c880b3269c47c884d0d4601640dc42e388fa0b8a401c3af11051fce29a8d451a9111c623889ac8fcf11fc360460b8462038c305822d13cd137e4d5847d09bd1f3e51a8c15103d145667485148a5f14bc4d74427884e26c21c4c38314420e223e1c2b3112d101e24084068f571eac4d347bb8c3e24723d5c7130f85146e675851a89bb0a7c16444c3856e1d42251c4dd100e128a258c4c3096224d203bc3d108fe1482039c07700e5199605e86648ea30a3c4ff828a8bff1d442ff479d91ca06e2387c4cd0fe5039e07388028b430da43ed8bc289af15344e0895c818f2f5c2d0409d82de257204ac9b90b2623fc67f402983761c4c143402585da11f41dd870f012a030c01283ab00ae027c01440538332014a012c3bb05da025423e870f0186135c1868551013a0eac15880c700491d861dd847d0606217204ac09513491d161d785888c5327a43f783fa8863269414c84308a1318a42844119820a046239bc9b107760fca33ec0990cf90da61b4898510fe21ac289472d8ace07444ae471d9332232427187178492181238acbc103c11c465e083bc8e1f11f408f46e392361aea1c0c4cd05da0e0226fc2ed0756137a346c987069119f612680930771137e4d5855109be06ca334c51312b9087e030821e8cbb1d6c44987aa8c8326ac4558a2a8c0b30a44ae45ef8e621b422e9c3f514260fc22dfc5ef036907f64b381fc83c307844c2887f10d627022d0ca3917c221fc3ed8bc31381090e13d82428b27346c49845859a3624ca2b8cd1b0ba5147633e85928a3319f468244f989f2164a28ac4f91a090996624826489c731243b044b98f76308224fc7bb1845002e3dd800a8407080c610448d8406308a245c20300150f1e3208518877b190428e43ad8c82307a1b4c8d50a290d0646a85be83c3078428a433b88c61204229431b8e2a26aa0d5c48d1365069e0d581a703620d043bd8126862b24e42b842f7942a26ba16bc80d1359035e06b865c820f1c7408342bb8c3e1cb4388870e855f138c4d642718b4226a209cc3c7032e04e20f5c9d31365055e0f5815684d30ad41d6424592aa1c5a0fec8d71365032606a8244817f032405f40cb81960c240cc803483cf16144d741db87a2127a01ec00f0079063629b879f0f3a0652099cb4d0dca12e206dc1db026626a40c880db079a0f3c060818d055e0b5a0c6cc530f7630a451781e7130e19a446a83688267036c1e589af01b60f4412389ac81b7076c3dd89a9031a23541b48a3301b626c459c8133146e09e40c889af0e6e09a4508832b0c6a11fc39f418d83b626a40c8827081b7076c4d4847f01b504ce5ec8b4d0dca243a06dc45f03b62f643dd89a903221cfc2908309060e0c7419088d506d228cc15d87bb11aa0da461189a9146a07f40998299031a030404680da857709e44e6898718a61f3c15d826913520c8418e83070612063404680da857724645a686e5121e2ce2138cc530f762d3451881e103ce0da44c38c230e8a28d2121c5c104e1076e15d81db017a13bc27484e7135e0bdc13482430622286c18d831d0642037418a83d10b5616a4303842107e50c5639289ac84870bdc12189af03b60f4418a85ab0b52181c4d8847f08be1cfa18ac9a7057613bc17b87130d36188a17bc2bb13fe23542df820318a628c40f38987094e30a4334868d1781090e4d386e5169a2f5c3dd81e10b7e1f6c519854d1782090a15dc1db0576))) (q (ReplayFast.packedGroup 6 0x28640c9820c914315c46a28719025222844aa49539b4e00941cc871919ea1a22445c8930efe1d3c4e5486b804e18b238ccd45106a176409488270b8634cc4a9448d89de01dc5eb85391852002c4d789ad1b3626c46708d651352269c5e0854d0416285c24687cf0b9234cc38c897f18a6261c27c8da707760e644458535169a1b940aa88c9012a1c0c0b7851b10d624344138129099a21060fa88b111462104333488b99c201dc5eb85391852002c5e0820b1352269c2a68a17091a1f3c2e489af0e3225fc629898709f234cc6b28d450a2602f428588c9012a100444588270b863524515856716722d346148a370a59222e4d883991b4e366c6b289af077613bc09484cd053207d4333899b0bbd1de65e0820b17ae26a44d3854d142e12343e789870a7230a4670809511922d340aa416f97ae2f044d489a70a9a30a44ad8b38804733845e0820b17ae26a44d3854d142e12343e7898711b626e4011851302dd1c6650189b08c0f10742bd888a85fb18cc2bd84d9083a10420bbcbd71352269c5e0854d0a2625720aac0c717ae26a44d38bc10a9a27042854129901610ca03bc9a700ee11fc30382990322055417e8309060e02f432d82fe80ef0f544d98607135e294c34c89ad100e01dc277894d0e32230c4d789b30d3216bc4d68807129a224c3ad84cb03aa18ac23688f90d6e281c23b81290dba05dc3d682cd0ef101de1ea89b3135a294c0c8860700ee204c14189a694a7181c0aa8a5193620a640c8847f05fa0c2418380bd0cb60bfa303c9ad135e224c1ea89b3100e1a644a68a510e32294c0ea88c30c0e11dc0ee89a694a70f544d98699135a25344d7880714a2204426c84ef0c22139c274847f1362293c4d582ed082204743e1c0bd0f8529460aa86cc870f26b4403897508ee0e1a3f9c90d0fe6225a527c9af1126201c05e82b3149d0a0648783990501156e35185370ab51e7e3cf87910b11293e3bd8a4d8b12103c1d787669463314c46449f3878620a23e2c56713e51cb6699872d135910ce47887c50865265667a8994822f0254200880b0bc2179c08b8226928b0254200880b0bc2179c0e681178b76013c51888f0813b008c08b8a3301391dae4a78a330acd0a061408433809e10cc3b545e5904e25145124511931a17942f38511039929263568a24948f013c2dd4a25931a17942f382270a2316ec02785110dde19e217dc8c9144a2032091c9ab07560e04176812305f5274e35089d30369291644d84010276136a521c827148323c402748bd929e22f41f149d99a9234cc136472d8276170c39689d88fe312e43f84a3f893e1fc251dc969093d1c5638a849e946f1b944d2480d8a1a181228fc72f0a3d1816406860509c528ce01188a102e928c6413813b0b861cb44f94a2f99ea26ac4ab89ea9457146c43545718b6222642b844099a9209b667a826c8557256420482aa93e7146c4358d4893d7149c41a496f8a4e25ba3f5c527129d136e41382950bc21ba43f588f1009e1b8a165c377059508ae08384db19d608aa0d4c8d5022e06a2288cdbb0a2110ce6dc8432809f36e4288404d809e013228ccceb0a311ba66e086e88bcf37042f3446b9b8211aa2ecc9eb0bb115c62b885d8880310042ec45d593d617524b0c5710ba9175e4f585d68b6315c42eb452992c214a22c2c5b10b0926fe2d88d3a92df25bc69d45b3824e269a1d6c5b30c9d04ce0998b4d0dca0eb2463c279123921fe121891c90830ddc3a048019b6a1f4c463865e891f1f1c24747e79366253434c880084b71e0c12d414f803e006c0a787e6902711fc0c883bb0a41184e674887e8bbb26cc4bf85ae864f11f419345598c260c52272c9b314561562234c9b31026259427789f3108106a66858d0d0bba06a423484e5137d28ae538853e8a7b26b44a3853c944f0bb40134475875a30c222bc47508ae1cfa377c3991b3119de377867694371aec4e548b7888226aa347c3970d1d1a1e5e089a719c216cc49d89f70d0e277a28bcc15178230a41de89a7144e145a3f4c63d0fd2286a38ec13f03e215f2317c9b108be1cda1e0c8b7135500c64d580310c5e06da131cc1517820da460e89a70782098c38e4a299402232238ec8c9072e305438e88c90d1f124c3474a219a9222844a74a1f982a078460e826307821c7446481d710b525564aa882688731d042a884389437187c0c983b0942b19a42b34111982a24ec01188a101ce05d40884a139372164c01188a102ea2322334cbd70cd226a2088c11104cd280650089ac8e5b305433d83950e5a280646b881d0e65278e1e9864893a7076421e471793de1c5c1324669934e2f042a6866884db09b469c46cb813e03d436786cb0685273630387229377065c4fe40d1832e0342268c19909a1266e1bb83790e8126661668a010371262e1d082188c9f33d432789aa9037234c4f146f18de2105a3b7c4670edd16861a085a08b5f26cc40d85ae908326cc4098965108120064d98965100122964d9896511492006400853e930b34cc48d476b8b761faa136c76b04d91dc6300876e8e9703843a5877092e302f417f496997820da24aac547027508460df82109273352446a894e926707845e0493187321f12487cd9d121d247667a89ab0a4e17420b7c9b90b26045c0b745e399c206aa140c2810bc51f163e285e2921f1f146d648979a9e) (q (ReplayFast.packedGroup 6 0x45429b86e7076d04c64d78a03136201dc01189ad13560d344d389a90e621a4c4d984eb0c3e1ae447c813080531f242474023894e08a44d68029022626bc4d986991b4e24144af8963100e25342aa8ce118a601dc5eb85391852002c1288023112634cc6b289a91362366415581d50a7a132c2d788c3178611b423b86dd16722d344f6858913ce168451d86e5055e062c46288f70f9e23246da867f130e025428a895b09f2146c20ec8a111aa1c62114c9ad0052044c4d789b30d32201c4a6855507a2008c48284d9045226ac0bc841d05da1bb467b8da719c2314c03b85391852002c1288d45112634cc6b289a9134e181c2bd89df0ba21f7c3bc813b104e0b1c3ff88cd1186128a114c9af022600a44d98699135a201c4a685550ef6224c110816f1b36338462980770a7230a40058251147628d44c384f9169a0e646d3890509b20f440118d451a6635944d489a702aa232404a8515080208141638179104e181c09d41a9856e104c3b3819b80ae18b20b7c9b3135a224c26585af11861b7440d41599a66025434480ff9a6626b409d85c31272059a014c9a7135e00a415584cd079613ac420402998a601dc0118a03099a0f2c6d38ce117ae14e4614800b04a2269c5e0820b0fb6127c3e7898709f226a42a684eb1a8a26bc4d68d331aca26c44ac875b11f2144c28588c9012a100407f80290fde079207fcd9913623514341815909b626ac2e18527132a3522014c9ad136225642fe875b084e23e427588930ada272a011c113135a1f9c0118113135a0f0c4d58029135e269c01282aa8047044c4d6802912ca1a641e189ab08fa0f2c2758da719ee314c4d788931a6601dc4d489a700460aac1cc82291b3603fc18881f510be165c1d98471017a084207fc077135226bc08989ad134e073c4b286990a7230a43fe894d126e0f0c67b89ab18a6224c67080c50b122d3445388ad0dca066c344816f035221dc4c784171386040c07f416f9a6626b429a85391852002c12889a71782082c3ed849f0f9e261c27c87031aca202c2f083c319ee253c486882711e2013c23581cd07c636dc33c86ad0b7205bc49d43b3934e14dc338864509f50aae36989b0805300a434b86951406044c4d689af0ffa224c23b85891362256441d890682d327044064029934e044c4d683c3135605a4012802882d3044c4d683c3135611f41e580771352269c1d98a03134e13ac4d689af0ffa224c4d889590eb617f447c84ab0aae05a40ac89ca841b08344e54029935a26bc3fe820109d6133c1558937112601dc4d489b1120e214434286a3005214dc1068422845326b44d383b3135e1ff444989590eb60ce447c82290a0a26b43ad889312b2282c42889a711f217f40ea87fd06221dfc42f831509f6232c2bd84c08a0b272c2c489c30af6239c456851e82d326b43ad889312b2282c4278851134e23e42fe87fd0c2a162c0ea831108ee217c0b4805909f61c7c35884c1133a1cd447544fb8c56269a261c3110ef622da23ac68908530d3467b44078b422f5c4d4875d055d0f0e4d788ab0ef6224c3fe858886a32d340638bd7135216b415742c79362366c1cc8128855f11d437c850a840b33844d58cf50a4e0812108c077135218cc14c84c28227044c4d341598bf60eda098c77b135a1d6c4498959139604c432e87ef0d6a14143758573055e056426683850fde1b6c30181d907960bac1084285901604ec4138129144a2774356895d0f89081634487188357056c203419b98a625520b8c8f9135a2564449875b0ee5044e08989af02e225fc2534171822601dc4d482050cda0d4447c85fd09de26cc4d689590eb6066c2fd8557076e05c44d580bd03561c043858218835726cc10082c706f2005c3a082990851066e27789b307861712089c35102262524102829900ee26a406989af12f225cc537866d0af61b7c47c89ad03aa241c449875b08ee049c3d1819b045a23ac39784fb017a042c45d417988fa148a089c077135208141a88da7021e044c2bd86e717ae235c614800b0d0623e42a684ef19c235944d789b30fee2744629868504a22f0410587db1476144c3e7850b10ba232427c89ad1a6607544ac88930eb61ff429a8095141608a430a87030356180436f883f107a05e436a82b70d5e0a120d5c5591196366426d890d076e06aa142c28510991fde03b89a9040a0d444d983cb1b4e043c089857b0dce2f5c46b8c2900161a0c2a684ef19c235946a283b7135633d429385d318a609442e88d330b4228ec3e7898711b6246c2ec85c51b32136c2e18d49129e1a2446488e30a151d5e23e87b28da707541c3462b8a6e1b4a102c2050eae26bc5378351129218aa3abc077135e08144d4835101a6252453788f9094726b40ea890711261d6c3fb420788fa0bb40ef420586a223e42fe89af00ee26a425189ad03aa2564449875b0ffa065444585370ce218f42b7402991f217f4364856f032600a20c3c207040a266a0bec1b90eae05f42ab86e7030e0edc1c6499b84ee1eca4aac8c902a9162e4ac88930eb6162a251c9ad140626cc1a888f90bfa13bc4d7895911261d6c2ab84ab07a213342b681f50946272a2b6c4cd06221dec1b789ab00ba015c4eb83b708fa0bb4216848d937615b2106c07713521eac05e820c86a326c44d7835112fe280a1a8c4a709190836158820106a2) (ReplayFast.packedGroup 6 0x19bc44181cf0911044e61485390e62188c2e98825022616ac2d48649010226c4699889b0802073c0ea81ef101d08d607d89af013e26b44bf87e684231c4c34d897f1342188a0b7c16f119105660ac810f0261080605e8299130506562538c28831b120413841519a6626e40a889ac82d734cc4d685b9112e209c2ed8863144905462b8894f0e3204a429a84f082470f4410e409f934e027c091800b017a03ec4d789ad100e253434c815109de13a427388110c2213640bc842105320d3c2654151801603ec4d689af0ec20a64508828306560f4410e41238016027c3b089b0810f287427583ab02fa0c0c05e847d0b1a0bb41e58381099a26ec42f832502461d0c14f808700f2025c37681b6813f269c2538077135215344d6816b0a6a2f5c5a68715017a1b9407d89af100e34cc629800b01b635946148a350a721a644c3891d17820554464889b0e06027c4d6816b01f601dc34c89af100e25344b28811135202f445881f5032606640cb8211032a08d204fc8a5167221c44ad826d040224344608151104e369c0948d9911a62334465857b031a027a0cac5fd135a23e4449875b09f6065211ac1f50d3226b4403894d12ca20444d884b709b908064d685351a6609b448688271b4e0b1a0b5c4a702d507566d382c682d7269c6298201046a0a644d68da700ee26a407d80d30a9a002c06d8bd7169a1c5451a8987123a1a6429c8c291a8a02f437289af100e25346998d6516720d44464889b0802091c27785af02d6256c5e0416b935626bc4d68807129a34cc6b2826d1a92225c41382950a221ab46aa88610b22075447c86150ef61c94351863d0d6e05aa123cd3318a62f5c38a8a35130e226c4d68da7135215346148d450dca2f044ad826d1a92225c30a8827052a1adc1a78a250d92041435685370a8d09164d589af135a201c30a88930ef61c9416686dd13c908d610080771352153400580fb01b6314c5a68715146a261c48e8539185235944d88d9b1b4e2ce4106c39919ea1b945a68d33135a314c5eb83511192226c4e3841d12ae256c5e04201817a002c27583cb099a0a6415281f505b6061c15a837705d6131449a82350462267c2108410830f13ac45888a30e8105f602e85c682e3269c5e084d6825f19644c140fb93660f2c27580fb02e2002c03b8a03025e0c0c23e8a231376061c150412f934e1c4c4d689590bfa04544d489ab0ba605f44d983cb09d626a44d3861f04e204bc19d869f0612065c13b82a082fb269c2fe89ad12b21c4c30f89b3135e06e43ac877b11f209142ce842702fa19cc33788e9091105c650189b082df30a4285416b8dba195a0a8c0bd0a4a1f4c2b988550532265c4c1411f820a047a03cc9a9008a0d7402b810500f2104c50241319a8a34cc4d6813b0b8628842a3411f808a0d744c44113969a1b9429640fb936613ac34280fb03ea26ca07dc3fb002e0de43a08299050d03d618382ca813f269c4d681d50ffa18f445f83b30582269c2fb816a804714dc4f2400b935e04c400582ab134d002e00580250016008c0a68131135a26bc4038893022626ac4418221075e1bfc384809f056203ec09287d101ea034441c811f0d9e260208fc0c307761b040a8811e81a3080427583bb096e034426885528017008c098869b135a26bc403894d1126044c03b89a90e6208340b88839104a0eec26c895f08fa05e437983ab05da056c331800b06221cfc506859f07c20f6c1ee89a705ea073c15183a0801726b44d78131100e01dc4d480230e62224c34d820d02e20eec08987e710721364379815b02f2106c20c812105da11f46a282470a7230a40058d3319c235944fd849102de2ce43848b4d0b4228ec20380290f9e27bc67b85c909f2236c4d3841b1b4e181c17e87df13be192c16342a38eaa216445f4171934e13ac011820d00ee26a409889ad079616d4398869b135e224c08986250b5616a4372847d02e20c443bf8477144626ec2cb83150f56180c1d989270e4211c4050838107561d0a0b8cce117ae14e4614800b135e26a45a68715018e1f3c2e48b39080e27bc27c85b5135a201c4498491045233dc46d89ad135e201c449849108fa0e64398869b1672369c5a6854d0a7230a44a68d3319c2359450e83b705da198c30382fd10ee26e42eb81711b360a8c4058d450bc204ec41388f1009e2f04235852d039a192434488bc85472124179422993521cc450e8028841b34cc01189ad13560d346a2852719ea338403b85391852002c0988a3b146a17242e881130dca2d3459c840713de246c20089a7135a26bc403889304420e6429c8bd7147628d4614877b169a2ce420389ef1b4e1c2444188af069a351429389a90e6234cc6708d650a9a073c35c8bc10a5a19240ac8689104e253c14a8d490bc207bc356898d009e11ac0e683e31b6e19e46cd81718a1205c20f7c9a90cf61ccc0b382a70036150c10c8a0f0317056c3604131936626bc27581310402062c188877b135607bc4d7818b0ef626ac012813083df26c40ea847703860f2c51181ee831726cc0988a03134e26b44d8875b12b2080427589af112623e41e582a3041904c64d984eb004626bc03b89a9140626c40ea813106221dfc3bd84770c3226ac0e185f507a211f45118187054104c64d98a03026226b44d788930046269c4d8875b12b21c4c04285fd084e))))) (q (q (q (ReplayFast.packedGroup 6 0x261c2a685ad101a147440382f5007614046b289651b4e06a417289a90a8619c44d284d9187a30fc12986c30d7e08641a1848102ae09a420884e70cfa0e9c12641a98ace14640c487191b321d844668244831308ac5e04183935e201c449822081af2404479879c810f26bc403897f008a00bc52b81eb118623044b54045808a13644b289b1010e26a4398854d17ae269403b8c1516720d041018969103e17043b08cf51aca00bc6a28da7169a16b4372850d069e09e448e80d7135215345eb8077182a041c5e040d7938e149c1a385d5058e209c09d8d33137103166148c3f13c5021e4d280bd102609cc438840e808b269452885a118a6269403b8c15135e201c52884b913621d8440f887f130e26a42a68d9b0076359401789651a8a369c05e84a7185218ec699804500ee129c6148c53182a12e44d88761103e21fc4c38d9b103a083459c4045810e00740228105018a0a641198755117503161068b38810f26c422f8761077623743ef82c7104e04ec44d88c9072e0ed40ba403b934a01dc60a89af100e00ec4a380c514a212e44d8845f12260bd425d808719ea314c1cc8d9b128624546b2802f12ca369c1a088930ef61f6c11088670b12207c253898710fe30a431d8d330352258c4af89a907420bc461f88d7072e124c3f086c30d7e119c17c890111ea08642a08003039618743e0869d1332060c06b81890dba13f20d4c8c91136271c20e89570ace05da062c0870076314c4a389b10732366c4898d65134a01dc60a802f12ca369c26c8341149e080c2d0881f094e261c43f8c290c760baa043c947136226bc403891305ea269426c847d13261bcc0bc815b0832224c3bd8a4f018a1d142c489a90f8e1f2415c81a9068500ee4d7880712260bd426c803b00861bcc4d4815b0e62187c0148882807734cc59c8341134a251c4d884bb00ee305426c8087007626a42a68bd70fb60bbc2d6850c85df269459c84d90976251c4d8808700762f5c2d684d90976251c4d88087007626a42a689a500ee30541a0820312d2207c38b82ee869f30544f7868f0e2d00ee4d280bd00ee0a64409827304fa00ec20742ef934a01dc60a8b390682080c4b4881f0b8209e448e8947136225944a18d65005e35146d389631352174c398861f03de1f7c16388270276226c1778b4d020e2f02043cb390682269403b8c15040617044a389b1135e201c48989431aca00bc4b28d4512c6257c26c88930ef6293c1108867169a2f5c2d085d30e121bfc1f282fd0dca1d7440f81ef0d86143461f8086868f26a44b185d30c3e15840f7433b8f4a049a18ac9b10eb617c217ec9a90ac2187c4c542f5805e0f441dd8816844f151c3ba822685e7122c2e08539182a080a177c6e5134905be4d883991b36369c67084f90fbe202c2f085e7039a16ec02788f1104e04ec48d8095004a05ba175cce119ea3514699891b0802202c2f085e7039a16ec02788f1104e04ec51481588597023c08180de857f261c4a24041880a23e4434402f805e26ac020877b135d016615b87310ea1010601789ab1246245c4938929134a258c4af8a5709b201dc0fa829909d626b405e8041134a01dc4d684eb053207d401789ab1246245c4938929135e1c941ea8615120e28444d48165057e0ddc24a818704721c2437d814b11f615dc1bd8058857f26944d789ad11260f2c14c81f509b2199c49a84c5096a0afc47c89a6857f26b43ad89a50be2182c31a832b133e114a020c9b1134e18fc44889af0e4a219c5278377112626a40c3861f0e6216a437d85ab0ac20e8410c859d0c06052c165402f934e0afc4d888f9135e00bc48b892712520edc4d6889300810afe15f8379135e248c48b8929076e26b41bb88930e8211f424e84950932269403b829903ea11042288439098614bc1ef81c3018a08e425080910b5616a425742cb91b212ba020c04113610afe26c8927122e26bc4d681f5005e24a427583b70796199c4d888f9112601063ad87ff00810ac6036840a80831ea42b2402f934a0a644d2807712ca0bb426c81f5005e0eac01c402f892a010401783ab07110abe1cc804e8557287442388490bdd0a9e4ab82828547208c47f89b8850720d449e858482e32f5c0b889a8848f16ac29542118bce084211ac46b07c60732113c13b0bc2209c2f388f10423291c0e6c22709de07320acc6891a8a05620e7c223044106ae15482be832b1d9c04b82a9111106364ab8133945624f44a740879356149c6708cf50b9227bc2e8891b0802021a089c18d0e7d03ee62988c9032a055206dc45908e6114a043c13b104e075203bc0fb135e01dc4d4809f134e1c4c34d897f0016036c089876113622524311821101a6021c2d588c1068d044e06d800b022604564d880f508be0f2c27580bd053221c4451889d0e82260c414882b062e0f22089c0fb135e26b4403894d1356036c1e5809f134e1c4c03b89a90c3e1a6c4bf85fd0e62174c108811511821e0c3a986ab0aba166c35181b905de08640d5827081b703ec4d780771352027c4d3869b0016036c3b089b10bba084206dc09f01f626bc4bf89ad100e253403b8bd71782082c4d489a70a9a285c24f8b4d138214a4389861f0d36002c06d8d6513562ce4099885d123a08d46a2811301f601dc4d489a7135e027c4d689ab12fe201c41c861f0e62257c36782190ce6) (q (ReplayFast.packedGroup 6 0x16ac02681c30f7a12bc0bd809111a2019c2d98241014204b40c28677068901361878303075602f409287c30aa2057405c843102c2015c02640b384c62512058c9ad112634cc5a68a39182a080c2e085c91aca26ac1d58d451362366446188c1120e1ef44bd8b3918a61f5440085ad04c60afa053c353004e029c0db808f0ece025c4bd819505520e0c48380b10166139c20f89b10d6609041358454813326b446188c1023a1b74265406781fa234402b87fa805b0f4401d89ab09b205e40aa8965007626ac17689a509b2106404c80931362230c460847d0756077c1c2830b13460c3c18680f101e600b44d781b300ce189c3de89fb135905561e8803b13560bb426c831108fa05e404981de8257080c40f8a0912a2285a01dc03b134d0476449881b0fe903164d68893062900ee01d89ac810f13bc4bf86cc808b11fc1e7878e8083235c249894b059a14dc33889908077269403b8045135e224c3bd811d11f218c40648b39010e26a42a683410fb62f5c60a85ad0a1a00ec0628a30807701144d28087135e224c3bd811d11f226a414c8807017a2844305810b0cba1f64042875b0076258c4af804112ca3514022811d11f226bc3bd88930c62269403b8299100e02f4508860b020a151c6708341182a080c2e080870fb6207c2e480c91352153459c8bd70b5a14344f784f90a4e14542ea80d30cba35940178da7075e1ee43d787b519ea085436586890aee30a441a8c5307a604ec2b388270ac60a544b781cb1a9213bc52440418b1225cc1d0804108ce1cbc2d186390d720cea08ec04519c20d044d28077182a080c2e080870fb6207c2e489a9135e201c3bd8893017a149c01d8d65005e369c4b1895f12ca13644d88d9b073204ac27784e909ce1624433811d010e26a42a683410fb62f5c4d28077182a0314629880d0b5a2ce208ec11d19ea174410288db130e314c2e9873105fa0cec301874f0aed04761d783bb13522694176847d0de605e44c987c70f92056c20a811d068606540cd84128257021c5a68341134a01dc60a87db135215345eb812b018a314c40689c1178104ae26c8965005e011404389b107760e646cd8ce10682269403b8c15040617043ed881f0b9226a42a68bd7135e1dec29388071aca369c4b1895f0256314c4bf873110ce2ce417e85ad02b614341a786f30b9a1454102412b969a0e6467089a500ee35146d3898709f214544a98c291a662f044e08116818b26944d4854d06821f6c5eb89af0ef6201c03b8c1512c6257c4bf873110ce2ce417e85ad0d9e1b0c28680c48193235c2498650810f06444d78807134a01143bd8893017a00ec14c802f14ae13641598087135e224c40389a50fc625fc4fd8a4d0b5216ac49640878cca13bc1108a4d136225d404280c90dba132a022c045010e04ac23f8191135e201c4d2829909b202f433282ff055a09a427784e70cb60bd43268421142208c2095c08718a6269403b8c15094e30a40958b4d02e20554271412b934a021c2538c290256269404384a70dca2f5c6298077169a145c59c412b9672269437289a90532060c5a68157017a04ac2a1894b1305055e0438c53134a01dc60a8bd70972168440f89870a32090c28e815709de26a42a68d65005e25946d3818913d615c40ce815709de01146b2802f12ca35146d38db31b6a1bbc341842d10160dcc399813b104e28943568d491a66253a0cec41d1b321d84699826d02d6193c5e0412b934a257c4b189af1352055c4b988d7187e1b0c36286bf017a30f412985330926097412484ef0532295c26c83430902240413481a3058612240e4850307b204ac4d488590d4608640ce819313ea08242ef412b8b1e042c10684810256064c30d82dd0a420c2441b420d9296260a0c1c08718a6269403b8c1517ae12e42d0881f130e090c28e815709de01144d4854d1aca00bc4b28d451b4e34cc0c18db31b6a1bbc34188ed085610b4090823306e61ccc3ef880b169a0f4c2b3851903120a8c4a780ff0bc9060e4d28d33010e314c03b8c150972168440f8987048614740ab84ef1aca00bc4b28d451b4e060c334820d044601144d7877b004508364a585470ace1f7c28c82a30276209c14a8129144a366435687610811008e47c87dd0045060e4d28045135e02f408289a5053228441184157934a01144d78299030603340ab8105142208c20abc02f167226a44d78183169a269403b8c150dca021c2538c2907a6314c5eb84b90b42090c40f89870a9a16b4406851d019a21c440382f51aca25946d384d90a4a083446a8157073a0e7c1398c3d187e09740ba82530b960b94134824484e734cc03b84a718521b946298c151a8a159c28c818913721c642ec8d9903961d843278bc082af021c6298bd7135215344d28077182a12e40178b390b42207c4c389af030603345a686e50b5a20342538c29048614741e988710a4a083446a880705ea35944b28d451b4e13640ab81b702ea264c2b38519031228bc5e085d90c9e072a122c24d082108360178b391aca269403b8c1512ca35146d3894b0a8e159c28c818913d6258420e813b1b32209c3b082950a22276435641cb9a8a25bc6a487f3104e0a5428881a98b6e0ffa0abc8d5021a043c022802f167226a406989af14ae03245a689a500ee30543728087094e30a41e98c5317ae12e42d08243103e) (ReplayFast.packedGroup 6 0xaa40608271015e1d4c061852100ca227c4c182cb07961aec31484cd133e172c11888bb074e02c401f839b053e0ee409b837080cb26bc27589ad03ea18a41e586bb01861d4c4d58783017a0a6406086810552124432f843f0e520ebc0dc80050ebe061414e852100c6172c2e38895073a0a7c09b8064815f26b451684eb03ea005c3a080f907aa26ac4d3807d0ba602f44d48873135a0f2c35d89af0c52369c05989ad00ee0f544d585d31352187c13881671852280c6cc84eb03ea0f2c36b86e107f602f443986bb135e18a46998c1509721fc414c8d650e1a25dc4be8707018a056c30180af096a26b41e586bb0c521ec44e98785037e077414f85210afa267c1178230815f06e439c875902fe02bc21f82c1030a351406b8b4d0fc2031c504863b13de0f4c4638649148903164d4861f04320d0c2a280af03721ec40b18147110902ce11087bd0386180c0d9834300c6171c3bd80b2818726b447c888a818326b4240809f0d3e1484188872b0a0e1974304879281671d6c19d40af935a1d640bf82d680fb0a640fa80bd09d60a1c3a08017134e0f5405e84eb05b60adc4d5829903ea0a1c0c986b9135a26bc05981f509d60a6405e82870e820ddc4d583d5134e064c16d82b709621ae40cc83d705520ad40cb82a5057a036c4de87cb0c1e0ddc4d689e900fa1d1c15284eb01b607d4258876507aa0a6405e8231099a03840588333072202bc160838481671dec47c8893099620844f4853c813b253c04e818c8163165425d8911095101fe4d5844108fa288c0cb807f036502be4db8112815714341a740a7935603b40818312813f1204224409993560d940f181b680ff0ba41a9407b80f602ac05789bc80df0b8c0f6406d88fa27f2034c9b3128e1cf4417406793661a94016880712fe1392023c3d108fa148201cc06d00d208da017c077134900b601c89af005a00ec4d5802f14ae011c4d681eb1362019c13b827d0745019e01689af14ae00bc02389ad0fc612ec0f589b1134a01dc14c803912ca00ec4d582ed09b2019c1df83ab08fa05e401380c3006f023c01b823c80cf269403b829900de00bc0238a57135e00b44d681eb13621f8c25d84d9007600e44d5807f075602640538066813326c44d289ab05da023c046861708fa21aa03fc9a500e2106c0a2808d0476185c158406f80760034007801109bd019e32d87870365011e01c803b10ea011a026c36106c60d9a023c9a71782314c01c8d65135e00b401d802f12ca1364026804713621fd44d64047934a01dc60a84b904161f6c121881f130e0d244d5847d05320bb467b8da7073200941dd87611852264c0bc873f19c218ec20c83db07c20f7c46d8d9b00ce1a2438c80e70756011a033c9ab119205d41d58026809b00ec4d28077182a314c25c820b0fb6090c40f8987069226ac23e80391aca26bc4b282ed19ee00bc6a28da712c6257c26c84ef12e601340f981e9185218ec033806f07320e8c2f583bb05aa11741358ce102f20ea446d83e11a66001c6cd8a1308021c640ea868900fe209a037c039007626ac23e804d03e613bc4dd84d9013226c402681f31226248401d8039135e259426c89ab08fa0bb41d581df09c2009c049860d00de06dc4bd8906813305e41e684de80ff2324500813a80cf13bc22983cd02a5013601c803b135611f427789a500ee30546298bd70972082c3ed8243103e261c1a482991aca25941768cf7005e35146d384d9009a0f344c981790e7e019c4d88d990756077c25380270126242461488dd02ea2d3469980fb1382208c3ef8284809b00e401d89ab08fa13bc4dd89a500ee0a6426c88570e82023403f83bb02f2013439f407f934a13bc01c803b135611f44dd88570e8202340e0829901820a2c4d7838706de03b41184067935611f4176823f0756009a026c3db07be08e201cc9af005a00ec4d5831100722484489830300fe00ec4d589af007213644b284ef061a25fc4d2830f0cb601340bc899300ce0a6423e891312420bb401282d5083202640cb828c813326ac04f8299061e0c3432d89af0aa2030404683f7051609040ae807b02be08941d5809b006e0e0c0db825f10c2000c33b407f93620114062404983c226a45eb854d02d1011647c89a68073269403b8299013201fc4d88311135e00b44b2803b13560bb452b84d908fa0c0c187830d004a0eec4c986f302f2056c20c80a70366011402489a9135a201c29788930c7e033401c87450476016415c862d0006015c4d3830b01ee0d940508127068a1d5433b40a7807626ac26c8965077605e420c8993134a01dc14c82ed07560ae4046809b017209041c18057083d02660f981f1007615444d5407f805a26bc01787f5135901364d283cf0099019e186830f0cb6269430686f300261114026c44710ad011e4b68037806e223a01cc0bd075601dc14c808f0072225404b807f00ba0e0c32d8047048100b60168915124a0f444b2803b13560bb44d284d908fa264c0bc8077053226bc1d580bd04d2029c017891f09b2259401d802d135e0c444d58303124a26b42978da7134a0bb448a83d11326048403b82b90f8626a45eb83ab017a04946148c15169a28e40958ce1016202646cd8399112634cc14c830f061a196c02c82030b8217246b280c70c761bcc0ad8d4516720f4c2d68265069202cc62987090b52))) (q (ReplayFast.packedGroup 6 0x26ca0abc5611365055600089c4828f1ffc4d9412f80021e9a096c0010dad04763be89b2822b1c944d9411388da26ca07dc00103c903d618c89b2801300244d940e986b226ca072c0010541037646089b281a725044d940d1928626ca067c92b1365029635389b2813b1aa44d9408b900e26ca044c8c3136501e64bc89b280df25cc4d940518b7226d43f989c9121e24c41cc8210809f1f340724047875e126a022c103020a0be201ec0030c5900de4d4860100a1000600089ac806326ac066827f0229002e03b89a48003000401889af0ef626aa000c9a708fa00c418889af03ea0f2c275800b099a00dc1c384610382288c4dd829f000212b425a83b7014a022c237826105a500de275803108fa002c18889af08c21dfc3c08975066a288c4dd88e50369002e01b8031096e11f40fa84eb05920ddc25b8311135e0f2c230845f07d20c944d2800b053207ea01bc03109d626c418884b708fa07d451189bb09b900c64d781f5079627a427581131352269414c8077017a224c451804f08fa0eac17689a7013a00f427589a50532044c4d481f5017a00dc023804f134e02741d5847d099a26bc44989e914221d6c265853d008a049c410860b038e041415c848701d603a443986b9006100f64d884b701a20b241bb8a1d030e124407d8229076e028426f8419023200f42de404f808e34cc4d288a31a8a2d3408980c717ae1c5403b8c15103e28fc01b8ce10b9226bc05e8299135235940fa802b13d213ac4d58cf50076149c4d88d9b134e17441cc84b701a20b2404e8c2906ee21cc35c863b030e220c2b088af1672369c0f785ad0fbe1c5c405891b0bc204ec41388f1009e08d46db86790d5a35244a78689020d011e4d2829903ea13ac02389b1096e01bc146819703321372037c0471362269408981f5053201dc05e84b7069a26ac4f489af112612441d7806f13520dfc155406f880601ba023c9af008e27ec2d585a90b31011e01b875b135e26945088947112602f414c89e909d60b6c4d388f9024e182c07780ed008e07d427589a7006e26bc44980850a6e044c4d489a501a602f416d82b705320a340c9894713d217fc2ba86b90dba0602023c9ab08fa1db40e389ca806f00dc4d280bd09d6228c01d89b101ea1d040c380470d0100de27580370bd626c201bc4eb134a0a6408989a903ea02f44d3809d02fa0c0c23e83cb006e0f2c4d28299017a0c0c23e89af01ba01e44bf821b019e221c436820111660c6a03cc9a5011100de26683ab05da13b445983b7006e056c03c848c822b0c0c23e829b078204bc27940dd805a26944d78115011313ac05e82db056a0a640fa828d08fa0a9403b83cb10da03743a0808d0462041421080eb0112125424b807106ad037615a8303054a02f414c81f5079613ac1bb87770962087406d832f06661d9406e411592fe1c142d485ab0239044e1ea89a481e721b4079403793560c0c07e84cd05da11f403b829903ea0f2c0898993092a00dc18d4047808e2694451803b0229011e18189af04de25fc27589f31362251c01686a5008e1c8a095c01f003626c4167862e824b04143c641218b720a4a083c9a7135215345eb8bc1169a2ce4372810680fb1a2403e411d928e273208cc1050f35044e4d583b713e203f426682ed10a503ce4d8898305e203ca07ec9ab08fa289a07dc6a5005a17ba07bc29907d60fb4167865b0e9a06ca078cb4d1265035e05e8118818b26ac2938cf519c2351446d89850bb100ae01589a90a9a269a060c4bb0c2a0594483402b934a00ac1ea89b2805700ac060897f135d03064d2802b09de1b3205bc5df1365021e04389b2805700ac4d4854d134d023e6cd82811361017e0fa89b303ee00b4272402b935a26944d780c109d2139c5f589a700be0f544d987ef053206445f686910a9a1a2c15980bd018a0bfc0fb81f103e600b440889431282023c010802b091203e2015c9ab00c215441d5802a811f2fac5f681d303ae27dc4fc81d10572023c27b838f012e0e9c05b82551379031602f83d50fde0314060827d07aa26cc06b80f6818b030c4d940c197d6269c1ea89b3053206445f686910d160acc05e86cd018a0a4202fc0c101e20f5402f40f1936613ac0fa84a480bf03c402f80f681f3224c3bd858881ef201c0c889a711c202ca079c45f05f103c602f88070322035c06180b2816300b405840d7853206445f58bed134e1a443458943128212244d5804312e1017e3458beb17da269c348880703ee00b429f8943128213944d881db01ae07cc0f8855109061cfc0c8889301e21ecc27484e701e6017c0d6865b05d21b1c1ee840c81e715442418bed17d6074c0eb82ed042e0b541d240f189121dec2c440d7934e1a2c5f58bed0d2207dc403802d0a7e25044a189ab09121dec4498588818b07dc403802d0a7e25044a180431356122444140c1897603140fb81f51366201c06040c581ae03141ea89b281af064405940c587aa201c25d80c38d4a0306016853e81670a644b840b186b214fa057c8f90a0d02760c9861f050d01f660a809c80cb119c3b84015801a00544ed403b934a07d427589ad07961aec4d7862900fa269c1ea89a9135601944bf803b01a61a9449f88c112d501961ea89ab134e01f42e981f509d626b41e586bb135e18a44d4861f053202f41fd80170dc21b5c3a084b50d02) (q (ReplayFast.packedGroup 6 0x58a08ec01513c226ca08ac01502b9044e00a81568103005404040fb802a051a07ac0150fe902de00a80b681d3005408e40e5802a0452071c0150225037600a84cb1365034e00a84f481a3005407a4009802a0022067c01501d1030600a80dc817f005406940bb802a0342052c015019d027600a80a4813300541824093802a0272045c0150115022600a808881230054418407f802a054c4d94079802a157a037c01500f101b600a806e809700542a440478a7e005600a89a907aa269201dc571135900a648c89a4802b005401489a50332004400781f509d6215a014c9a509d60f2c00a829903ea1a14143819701c9005600a89ac802f0cb40ef4015802e00a41a689ab06060054277858d065a080200ac9af002e0d344d3815f11f2187c19c88930ffa00a40258047002e26bc1a689ab134e057c47c861f00520c0c44987fd0b5226941e5847d00da005c4d789a7069a057c47c87fd005221ec01d81c713aa06ec00a403b935e005c0af8339134e23e4025887d005221ec2d485ab0c3e01fc00b834d135e269c4d5802910f60f2c0af88f90c3e0ce43fe887d0122005c4d789a710f6229c45685a90b56057c47c861f06721d6c449803b1102191c0cf87ac812315ac0dd8135002901fe03f89a7069a26ac02183030dee169c031836e80ff00ec2b5406d8b121e7c23b85f3067a15bc0dd867504fe047c09a83c0808f011c0f3849b0e4e1e443bf887d0e7615bc0dd85f3036a26ac23e83cb038200a418180170d42160c275873f00fe1094194404b82be26bc38d81bc8077057c00b89af134e17cc45688f90eb61ff41918907119e21143f2402980521c2c37e89a50532005c24281f5135e25f44bb815f0016269c47c884d007626bc3b48016807726b419c88930646241c26384bb012208e40a5859d067a19cc337887d074208b416280e30f12087a014c9af002e00ec02580290a9e22ac4d589ad112614bc0f384770796070c2758a2302a900a64d6806d134e057c47c861f0df621344d5847d0096057c3ad89af112613ac0fa83cb0052286a036c017069a26b2025c9af0b9e005a01dc9af002e20542d4854f115626ac05d89ac805313ac1e589af0622130c4dd819902a9009e2148956803310a44114017934e2694451815f007626bc4d288a3099a005c27783cb076e27c407d815b0fde0ddc4d681870c3e010c00c84df0e6200a44414019899a26bc27783cb01f626b41bb87ef02be23e423e800f03f2012c4fe817b036204b42908165062221bc31886530eb603040c281b8802f26940af89af003207d401384eb02c2005c4d687ef06f21d0401d88570a5e01b2013c01903ea03344d2829909d60a1c0cb8199053e058200cc9a7034a006418181f508fa0f2c2758a231376039200cc027034a11f417683cb134a228c1d589ad012626bc449815f0eb623e400c801b003a015c43283110aa219740e181fb0131024e09a8092804f26bc0d2847d05da07d44d680bf004e13ac31440bf8796069409a8092804f26bc449852f04420eac01340bb838226bc23e84cd101214bc2758a23137604ba049c9af135a224c0af875b034a0eac4d288a30c3e11f450e84cd079602ec01080bf01260eda05fc0bf0ef608141c587ef0b1102fe010804307560bb4100830b0aa2018c0e180be817726bc4d6815f0eb60eac4d282ed099a0f2c15c81b703c6025c4bd87ef06ee02ec468896709d61aea0d2c9a502be228c01d412f853e04ba0d0c9b903c1063e293872c826b13344c940bf800a26bc44987311356187c05f83430b4a076424081a10ce21a8c0d5877f0b12069409a89ab06ca063c1ba87f905b222d209ac2e1024d02ee05d813483df174c0b381ef120609c2102c731008628740144201840e26aa0afc15f136107f63f989ac818b010c4d5834d0189072e614851719c2305449d8a33039507ee4d788930b561dec3de82f70e9e21e20c0c02f182a06020f6cc150e22098c344876b031907ae670851b0cd2159a024c049134d07a66148bd713521f3c504866b142d00066cd89b1121e24c4157800080fb3054406807c83cb2f044e08c29182a159c015895c83c70eac38741e19a8a237409d41db812a1c0a0ebc8350ae103fe6a280fe83ab100444c870283a7161c24880cd103106a66a289ab0ac625bc6a481a8806333d44e38d651356338429383c30061074609d81cd904e176c0c4cd9b1362369c1cc81cc8063184c01841819782269c1b485130301035e15980d680e7090c0c485270ba100e601c8073063d04fe09f82bc806333d467080c502b2202c01841cd8bc20732018c5e1006107365208000830318ec17d40319486000200aca4b0061004e0098014800300040c085e683971a1c2b141c9805e287a022c045134906b63a589a4814f03bc05340f780ee03da0d5c7bd13a503e607c89ae824b04944d2412f83ea04ba0d1c299035504e60f88138833b07cc2bc4133826609b20cdc2a7145d06360c6826c832b01dc60a8341040502ae60a80aa8313207c121868c830b17e4477842680932f0402440018002073203bc077134900062dd80010dc5030e06189b2816302c44d9402d805a26ca0c1c2fd1365060600086e882ff1fa44d9417b800207f20bcca111365005e000801682d3210c4d9416580020d2a0b1c1db1365058600083fa82bf0004501415d8e92) (ReplayFast.packedGroup 6 0xe640a986890a3633d42b3830f00ba0eac485845b09ce0132034c9a50022003c00682b3117101964d289af0022003c00680bd0532137c3bd812f134e23e43054053812200bc04080d5016100d64d2803502fa0c3c4d3819900ba0dac116800f037e00344d6802f005a26bc032805308fa20cc03481470f6501a6187805d0332003c00689b106de0f0c277890a80a7224c3a7877f00a50196449809d0126033c23b874f00a70c9c3d1403f805e00b40488069011201e201ac9a51356014c4d489ad017a26bc01a85811096034c1e189a5001a26ac0668199017a0a6427780b700da01bc04f81f700c900d64d6800d1356014c05f89af019a047406289ab135a00d427783c2806b26944d580bf135e002c15b805313520664008800f005a215c0fb84170cc2369c4d589ad078626944d7800b18a601dc60a8053097216843e7898710fe30a431d802d135622ac05f82b7033226a404f8009001e004442b80bd006a0ad415489ad053201b42268449139e11cc061803f10e208c423280e1036e084c104839d0f9609341c98300818726bc0058c531aca33d44d58ce10a4e19043bd846711b6124c32e88c91362366c0614065934a26ac455800b053200b43bd856900ca0e32069c9a5135626bc455800b03320a640168311071a0f0c16684ef016e01b4037860103ee1dba066c02f005a20cc1dd815d136103164d289af0016314c4d588ab1aca06fc4d48cf500ee305425c8199017a1b940178299005a0c44184882d19c2149c1e185a1016e01b403787cf10fe07dc4c3841711b6119c6d3838d0ec606d409e8b39169a037413189b11b36030e344839902a102fe4d289ad033202f44d7800b076213bc1e14053935a02fc4d2805b056602f41d5830f00a6120c08081b70156020a05fc9ab015726944d780870785026e4d2829903e2065c1434099985201dc60a802b0416285c31d89af0016314c04a851305f5025e1058203135e002c62984f9130e0da440f408b805e00b402f811f07e5019e4d2802f05320a3c1d884ef00bd018e4d280bd09d20ad41d8404b83ee02da017c9af011626b2013c3af0b11002e00589b100ce26b2012c131021e03fa00cc9b111f226b4048889302e6008c07d81b88017269400589ad011600bc4d4804b134e187c00c83bb004a026439882990c46018c4d289ad005e26a44d3861f0032012c04580c3017e02ec25d814d01320aec14c87310776009c35c8097039e03ca04bc893048e1dec08a888d115e22a447a81a702ca141c3a786030355018e4d5852f08fa1d841d582ed01fa08041b7873f00c6118c44986bd012e135404d823f063e056c2cf8643067e1a8a04dc27704fa0e8a04bc02d038a062c0a44025935a224c00c808b0096088401289aa804f019c4d64019935a019c4d28019005e2f5c0058c150fe212e45e0820b1352269c2a68a17103e144c0558279020e14746b289ad0116012c3828027134a1bfc00c8d45005e26a44d3854d001630545eb84b91782082c50b881f0a2602ac083861f135a1d8469989ab19ea208c04b813b022607ba04bc9a51aca26b40178bd7001630543f884b91782082c4d489a70a9a285c40f8513015609e4083851d0ec233d4699882303aa0732013cce10a2a025c4d2802f1352269c2a6800b182a2f5c25c8bc10416285c40f85130156041c67089ad02261bfc6998026812f34cc01682a303aa010a013c5151a8a26a44d3861f0546056409d81ef19ed00664d2802f17ae002c60a87f109722f0410589a9134e153450b881f0a2602ac13c81070a3a35944d6808b00961c1404d89a5005e002c60a8107135a012c00c80970ec2338423a4019935a012c06289a5005e002c60a81071352269c2a68bd709722f041058a17103e144c05587f104f2147401389ad019a34cc00c40cd934a1b945a68b39005e26a44d3854d1782002c60a8bd703fa00946148437146634cc4a740c5878626aa04dcd33003207540168042812f0f0c4d54027935a146401380970076026c0fe8d330265026e6b281cc812f0a0c517404382960732017c9a7005e26ac02189ac80ab035c4d2402f805e022c4d6402f934a359404b80d3005e30545a68a3904061eec04d89b1134e338459c80f1103e172407280cd029e049427c89ad1a66010c40180c5123607340f0810500aa0ff2092c9a5005e30545a68a39040603c440f802b01562f0446f40e58ef6012c07289ac81a726b44d38043069a26aa04dc099005a012c096814a812f025c4d880671359025e02589ad005a026406983d108be11fc39f814f135a00b404c804b0116011c25d80d307a2019c22f8311008a025c44f831703a60fbc04d813e812f025c0a68124812f012c4d6808b00ce053c04c802d01a60f4402384bb08be0114188801d036e025c44981d2804333d44d58d451a66208c200818f03990076010801d13620b443174033934a0664019416f8fd6146415181fc82d720d401d4051802a0142033c01500cd030e00a80c2811f00540474069802a01a2058c015016100b600a802c82d300541134165802a060a0b1c01502dd058600a82ea810f0054043415f802a05aa0a8c01502a1057600a825b136504a600a8128822f005408b4157802a28920aac0150865054e00a8718829700542724147802a11a209ac01502fd04be00a8178825b00540b4411f802a)))) (q (q (ReplayFast.packedGroup 6 0xc449877b006a03244d28009135202f414c81f700b226b41e18d45005e26bc44982210ef6002c6298ce100ee30545eb87f104a212e42d087cf130e35940158037005e03e44d78ce11b3626c40058c5300ee30543f8825109f21ee46d38399006100de093874f019e050c2a286bd00521ccc6998162806b26bc01780f90ef60f0c670800b18a601dc60a8bd7097216843e789870a2a366c4d887f104a213e44498d65134e032401a87b91b4e0e640184035805a00bc0238d450016314c670807708f2355c69985d503ca26e4021851b004900ce4d58cf70756015c3448d33017205ac41a894f0a96202c0fe8033104e07dc0008287136a139c49d8035169a01dc60a8c2902e100d62b3804d05da0c2a019c9a5020a02f401689ab0756015c08c841301421b440ad80fd0e3a1542007c9a511ba039c6cd89af0016314c6708077182a00243f88251135a359437284f90a2a00d41e18d450baa202c0078032806b26946708515135e002c6298077182a00245eb87f104a213e446e80e7135a35943728cf70d122d3459c88351a66253c6cd816b101626c40058c5300ee01440e54033935e2d345eb800b18a601dc59c85168023338428a89af0016314c03b8c1500121fc412884f901ce366c4d68d65185200444d689af19c214540058c5300ee30543f8825109f223740738d65078635142ea81cd1a660682008ccf70d1205ac41a880b07a6159c49d89bf03fa209c69989b50001003e4d683c311ba039c6b28ce10a3627ac0f08827011e00366a286ad1a9234cc4a74009934a26bc0058c53135a224c6708005017a00bc03b8c15005630a40c882b3010e1b34031862700ce139c00480ab06821dec2938d4505e6080c01384f700aa094446e81b705be2f041b480970c761f3c4c3800d11b6145467a88c9061a0184241804d06a900362ea800d001e002c6298077182a00ac30289ec801f1a2428d8cf5061a01842418355009a159c4f6895c801b35946cd880b11ba351441a81e1104e023c3568d491a66253a004c9a5000a06444d7800b017a0acc1738626800b26944d68077182a30a401981030572039c01a8ce1000a016c4d7800b18a62f0410582f304a2025c00489a500ee30540178199135e002c059802d010e047c05e82b300ce0ec40fb88111782082c10180bb09ce018c4d88103020a10d46cd8c53006a224c6b28395185202ac3bd80f906d2219c5a688af0c761f3c4c3800d061e369c0b0400d934a351403b8199134e366c02d8ce102121b9460a8c2906d608b41ad8b390fc207241de85670a2a146c4f585d5004a202c413808f0352120c3dc844f0c6d00264d5830f09060eac04140058022003c00684df134a01dc60a84b90fe226a401982b9006a3384002810301ce042c0828199135a02f461489af0016314c0318251001201740768cf507622d342e8834109de031c0f489a70c76261c02088db119201ca004c9a500ee30543f88033057200d467089af0016314c128819900c612e44d4810301ce042c08289ad1852002427785a10c761f3c4d38987008213e4464851500e500264d289af0016314c03b8c15097226a401982b9006a001408180e7021604144d68b4d1472031c0f48987006e26944d680330572040c07389af00ee30543f8803519c2002c6298251000a12e40cc80bd169a28e40f4898709f230a4063863b05320a1c0fb89a905120e5408281bf0a86252c464851500ca0c3c67a868902d620d44d2800b18a630a403b8c15018e18ec4d48543129623246708cf50d1235943bd889317ae1b9401589a7178205dc2b38563137e07f441382950012049c3ad80010d5a143c59c4037810226946b28077182a1fc4670800b18a6094427c8c290c76066414c80bd050e07dc4d482890ef6224c0df830f19ea236c04288db1aca01dc60a87f10016314c12884f9112626a4017802d0fba252c464868902d620d40348159011626a4017802d0c0200dc36c89030f6a119c03680f8811706e4045802f005a01bc03681cd08ce00fc20b81410879022e0a581cc810b02144d2819900160a6405e828703ee0a243bd8893005a05240ad89a7024e1d1c3ad8737136210ec3604085934e0104093855b11921d6c3a78da703721a244d88d9b0c021ae421a813502a502060328041134d01ce03b81bf00a626c46cd8d650786338460a8c2902ee0202034c7dd005a0344037806d08ce1b6420b86010ca9002651e8d65005e00b43db80f9001220b40368467082e07340a0803e80cb26944d7800b18a600cc15c800500ee30545eb84b903322d3451c81e9130e00d46708c29018e18ec4648515135a040c0738d650fe2094427c877b11261b94015836b134e2f04116824b010a2ce428d89eb1b36099c0b5880b137e07f441380011a6626d201ac9a50332171c0768035001626ba01ac9a5017a0a6403183b10ea2019c27784e7136210bc22f82d1011500ce4d289ad006a01944d38069055a00cc0658d331a8a237403b8c15097226bc0058c5319ea0d043ed80730fbe1f3c4c38c290c76359400e88dd0016314c0ba88c910460742034c06919c226bc0058c5318522f0410582f304a201dc60a8203135a066401a80651362269c6cd80631aca1f6c31d87cf130e13e405b852702ee138c28a8080816f0044007800d09bd027e277844c81030664007800d1b4e) (q (ReplayFast.packedGroup 6 0x35944d4862100a600844e08bc0801f34cc44d85d9001e01dc614872d0051003e413801101f6017c02c84fe800b269400089af001602f404d83bb000a064c00a4005934a00044d389af0016314c6b2800d00ee30540048bd7097226b4372802b18520014007852706821f743eb8a170d3a07a431d824313de232428e8b4d02ee17ac2b38cf50a32255c0eb8cf512ae2f0434e8077182a00ac6148d3304da05bc4138295000626d43278b38802b004c41540119b4e0054163400f801a00044d5835f040100164d280bd135e002c04d8001001a1e5c00489a9000a00bc14c830706060c7419082bd0cb626ac04680590fba1f5c02786b9037203ec00e400d935e002c008800f002e269400780010022269c4d7800d0ef626b4449800b017a00bc03b829903ee027404987510776009c3ad812f11f203d412086350f5a182c2778531052e042415c80ef01d6036c06785bf073e01ec24380e8804f26940088001017a0a641dd89af0016007415c80330461005e01689ad005e01e404884bb0002269422f80bd05320eec01980450461003e00889af001a1dec4d68017001e009a00bc9ad000200240068011002e0f444d7800b006200ca013c3d1000226bc00580270067269422f80bd0532007415c8259035a0fcc1ce839f03fe083c3a84031935a0004004800d0022005c013c9a5000202f414c8231003a0ae200bc9a507a2117c4d7800b18a601dc60a8bd7097200ac1a08a170f9e261c3bd88931aca34343f880bd0dca00bc14c802d185202443ad812f119a20446d387ad043a0a5c5a68bc1009233d4463839d073e0c7459c824b138e066c4ab8d330e7e036c01d894f08f6216c327815e802326944d7800b18a601dc60a800917ae12e4015800d0682285c3e7898704861dec4d688931aca343400080bd0dca0a6461489b11b3204bc6d38b4d134e2f0402480230496147459c8871046214640828525129608ac0a8400f818202244d788930126029406780e30236279447c89a6801b26944d7800d000226ac18180bd014e003c3b089b0801f269414c812f046100364d28001135626bc0058005135a02f414c875103ee196c00689ff001e26c43b08000801f26ac181802f005a024403c812308fa0ba400b400d934a26bc00580bd000226ac0338761136100264d28001017a00bc14c802d03220acc4d7800b010e1d44033811f136200244d282b3017a0a6400089af00161d440fb819100ce26c422f8087135a00bc07c8055075e1d9c017802d023e011c25d82f8801317a44d540039b4e055a000c9af0016314c6708077182a00245eb87f104a212e44d68d65005630a400189a71782082c3ed863b0f9e261c27c8d33000226ac67b88db142607540e681fd0a2601f2000c9a5000a003400084ef135e002c6998077017a026c0d9808d033a00244d68003134e314c6708c1517ae1fc412884b91782082c3ed87cf130e13e4614863b02ee144c04c84e319c2145469981d513620e641dd8527135e1dec6cd800b18a6224c6b280771852369c0e68151022e07f428d8d450bc6159c1be847d072e00f4064400d935e002c6298ce100ee305400487f104a212e400189b1134e2f0410587db0f9e261c27c8c290c76366c6b2800d061a26ac67a852702ee236c27186891b4e0e640a8400d800626c44d7800b18a6338403b8c1500121fc412884b9135a00044d38bc104161f6c3e7898709f230a431d8d9b09de003c0bb84e30a2a0032007c9af0016314c6708077182a00245eb87f104a212e44d68003134e2f0410587db0f9e261c27c8c290c76359401589ab19ee236c6998a1303aa07340fe851300f9003629383c5135e002c6298d6519c2369c1cc81510d12146c67a856708fa235c24985970a0d000e4d389a500ee2d34001849311ae26bc0058c5319c230540048bd70fe2094425c80c70f9e261c27c89ad000213bc6b286e5005630a405789ab19ee236c6998bc10092164c0ea8b39049604440f68da702bd000e4d78009000235944d689a50016314c03b8c1517ae12e406387cf130e30a431d88c9000633843f8825109f213bc372802b1a662f040b881d50ace28ac59c82671b4e057a000c9af135a224c00080530f0207744d3400180ee305400489af0016314c0008b4d009100064d7800b18a6338403b8c1500121fc412884b90b421f3c4c384f90a2a000433d8003001a35940e6807719c226bc0058c53182a002425c85a10f9e261c0078d330129003e5a68001072e00244d7800b18a6338403b8c15185207f46998a2b0ace05c2006c5d70b6223fc344400399c234cc04a4001934a000c4d3819301ce33844d7800b18a601dc60a800917ae12e44d685a10f9e261c28a8d9b0fe2094427c89a91126359405e802f18522d340b880310ef60f0c07c8027001e00442b381050a3627ac0b580251016209c00081a9001a1f243e380570e66104c0b64031978233844d7800b18a601dc60a84b90f9e261c28a8d9b0fe2094427c8d65005633dc3448d3302d620d44a7880b03fa209c00089b51276092a007cc3d187e235c24985330dea141c47e87ec800726940738ce1135e002c6298077182a002425c89ad0b421f3c4c385151b3626c43f8825109f226a46b28005017a0a64031800f020a00cc4d7800b18a601dc60a8009097226b42d087cf130e003c4d380e7169a) (ReplayFast.packedGroup 6 0x261c27c80071356149c67a88db1aca00ac1a08a170c762324344883502d620444d68d330bc607f441385db000626d42b1856702ed001e4d2800b18a601dc000881d18523054016802f001e12ec0fb8047010e12e4504898700f20f4440881f303e200146708551134e2f0410587db0c76232428a80150eae09ac3a08d33012a359400489a5001e004401784bb005a01e41e88d3300020ba437680a9015a369c0028ce1185201dc60a881d04f6002c6298251008e021c25c8a09130e13e44d4806d00de007c00d803b075606bc2928129104e07f4012894f131e001c2c086f080230f9c6cc4009985201dc60a89a71782082c3ed863b1192004428d4005801226ac0028761136100164d6800b000a00046298077103a305461480130ace2d340b84013800200244d5800b0a7630a403b8c15103a09ec00284b91412314c4c38279069233dc4d38bc104161f6c31d88c9138e255c0eb819b0036007c2928d33031a07f46b288270bb6005a004c00f0976002c62980770002207400d81c7005e30546148da7135a00240c889a7178212e41058a090fb6261c31d82431192147400c80230ace146400e83bb1b3234cc00982a303aa359440581691a8a0b04483401d8016314c000881d0046159c4d28d33004e366400080190016314c03b881d185230540048191097228244c389a71782082c3ed82430c76232428e89ad017a146415181d51aca0084084801c804700240c88077182a30a433440138016314c03b8001103a30a460a8009032212e45048987134e2f0410587db0c76232400d801f00321494121851d032626b46d388d504e2004c3df88930045004e28c8cf512ae004a013c00b18a601dc000881d185230540048191134e2f0410587db0c7623243b08d33004e01dc0048191182a30a433440278ace09b44d2800b18a601dc000881d1852305400489a703222f0410587db0c7623245eb84b91412261c6998761113626b4121851d03aa33d44ff8da70dca00ac6b2815f16722d341d64019934a002c6298077000220746148c150012064425c8a09130e269c5e0820b0fb6090c31d88c90a3a06644ff8da7001e007c00d80bd1362366c0958435097a12fc22182a9056a201400c86690acd00663b08cf5138e255c009cd6502a100264d2800f0976000400f801b005e0a6401489a5135a002c00080bd00120f440138013134a26b40058001000a02f4004801b003e14941e88018802700c423284e70896004c15e4031934a02f44d680090016019c15480630062269405e800b00ce0aa40318473133e1f2c4d280bd053204bc06f4031934a00041e88027017a0a6400e810907b21cfc15e808d0c6900a63178747066e0cc42f680d88043002c6298077000220746148c15000a2f0410587db0c76232400d801f0a4a369c0948827142a008200cc9a5001e01dc69984bd1b32000405a8c29182a207413d8bd7097228240058c53130e09e44d68da700562ce42d0863b119214746b280191136075409488270042159c2d6895c804307f400c826c803b269414c812f046100460bb8566801f2694000800f135a02f400883d1077620dc01089b08023269c0058c5300ee000440e8c29182a00444d880051782082c3ed863b1192002c6298077000220746148c15002226c400284b91412261c13d82790a3a006c00f85251b32369c4d68d651a66007423e889b03aa04a441381fd04da19a42b3401d800200444d8812f0039009e0f88197026d00464d28001001e26b40a2814f083604e44d480270022117c15e83f901ee06fc0cc809f00a500464d289ad0122004400081c7005e01dc14c802d11261dec097807104ae07dc20b8079134e030404480af03ba15fa013c9a5185201dc60a8001103a09ec5eb84b91412002c629898704f2106c0a28011135a071c372802b1b36269c1e383f51a662f04670892f0a4e13e40868b3902ce060433481eb03b6159c4a7816f04ea06240908b4d04cd00464d28001001e26b400f801b017a26ac23e82ed00222694000800f135a02f401383d1004220da013c9ab08fa04bc00e4011936205143608761083604e41dd806b082215441f883f505aa004444984d30402115c3a3846308ba1acc3b2836d01461e8411680e080430664004401d934a0a6403b8038801f269403b829903e6003a00cc9a506060bb423e89930e7e12cc26484d307b2068c03a806b063d005e6d387611b32055200ac47d00fe0f3439f4011934a093c0d1400f811a01c2006c0910eb6272a004c9a5012200bc14c802d00f2012c07a4005934a02f40c882b300cd000600089ad0012003400280110f2a1e2c3cc87dd0fae269c4d28c2900ee30540158bd70682285c31d84b903d21a744f789af136204bc6cc80bd005e0a64195860b0c6a04143ba800f003100464d5835f06060802007c9af0016314c03b8c1517ae12e40158341142e090c614863b119214742938d6507a21cfc6d3847d19ea0f4c4e3856712ae0542002c9a5135e002c6298077182a00245eb84b9135a001427785a10f9e261c614863b005e0004006878b0f2e16246b289a9017a0a643b089ab19ea21fc29387dd0fae0f0c3da87b70d3a351446489c7001e26bc0058c53185201dc60a89ad0012001427785a10c760034000876113561f5c3ee869d11920f0c5eb84b910fe1f3c4c38b4d134e))) (q (ReplayFast.packedGroup 3 0x2f414c80030ea20acc017800f0976001c3c0877f019e002461481951412261c3bd8cf711b602c44d58311135a224c60a827b04a213e400f801b038e149407d803f10ee07046d3801500220542006c9b11b3610d425e84bf100a369c0a84007800a26b44498001038e00bc4d3800711f20032003c9a5017a0a64001800b0ea20acc0028ce1185201dc60a8001103a09ec6298251032a28244c384f900562f5c5e0820b142e18ec464851500120ad4154800f003e006c4d88d9b086a12f425f88051b4e0542001c9a50002003c01784bb005a07dc0028ce1185201dc60a881d04f6002c6298251008e021c5eb84b91412) (q (ReplayFast.packedGroup 1 0x9ec0058c5304a202f400181951412261c27c82990ea20acc15a82a9001e007c00d80070ef633dc46d8009001a269403b8001103a002c629800519c2) (ReplayFast.packedGroup 0 0x26bc00089a50016129a000c9af1aca26940028ce1185201dc60a8001103a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000008000005000000000000880049000000820100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000008000005000000000000880049000000820100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000008000005000000000000880049000000820100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 59, 84, 87, 90, 103, 107, 156, 158, 183, 205, 230, 234] 0x44000002000008000005000000000000880049000000820100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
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
