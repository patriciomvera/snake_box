import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13f677282)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ae354698c3)) (.fork (leaf 0x19a2744688b) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1558fa)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b435865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x101147) (leaf 0x1d6394718c3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15d6b3294)) (leaf 0x1822e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da344668c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1458da)) (leaf 0x1722d452835)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea35462895)) (.fork (leaf 0x1a224447889) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d234464889)) (.fork (leaf 0x108a0f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x16bed029c)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce19c23827) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba3546689d)) (.fork (leaf 0x17627c4d893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac6786f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 40 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x145683286)) (leaf 0x1e62d459893)) (.fork (leaf 0x1ba1742d84d) (leaf 0x10e1f5))) (.fork (.fork (leaf 0x1661cc1b833) (leaf 0x1e635c69853)) (.fork (leaf 0x19e27c4788b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2b9)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239452865)) (.fork (leaf 0x17e27c4781f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14c8e8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xee1a433827) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422644a889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15369f28e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619431823) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c698c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x176ee65ca)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2844e895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c2344678cd)) (.fork (leaf 0x110a1f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1de2fc5782f) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 42 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 57, 89] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 46 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14267d284)) (leaf 0x10e1b1)) (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e635469893)) (.fork (leaf 0x19a2b44680d) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x15787e)) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21b43284d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x160eba296)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da374668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1468dc)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x10218428821) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12e25449883) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844e821) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x150870)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a432829) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422744d81d) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x20220430841) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e2c45782f) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 41 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148689288)) (leaf 0x1e62ec59893)) (.fork (leaf 0x10c15d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3646a895)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d239c718c7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x14d86a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xce18c23827) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622b45288d) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x157ea8290)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619c31823) (leaf 0x5b036))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21d439855) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1538f6)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x103145) (leaf 0x2023846e8d9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e2344668c9)) (.fork (leaf 0x13623445883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 43 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 47 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14167b284)) (leaf 0x1e22c456891)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b6354698c3)) (.fork (leaf 0x19a2b44888d) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x15687c)) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15e6b5568)) (leaf 0x1101b9)) (.fork (leaf 0x1ca19422825) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4b893) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d432855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14ce92522)) (leaf 0x1ea2d452895)) (.fork (leaf 0x1021842e851) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x16228448889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e891) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x14f8ee)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121892))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1de39c5786f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 41 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 49 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x146685286)) (leaf 0x1762dc59833)) (.fork (leaf 0xba1542681d) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x15e27c4780f) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x63e)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea39462865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1656c3298)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021e43b839) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22c454889) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1488e0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x7))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744a893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1528f4)) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61b43582b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10d1df)) (.fork (leaf 0x17a2844e81d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c2344678c9)) (.fork (leaf 0x15226444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1e638c698b3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 42 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(finish h)⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 51 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x143856)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4888f) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x18ff1862e)) (leaf 0x1aa33462845)) (.fork (leaf 0xda1942682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ca38c52865)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x161ebc576)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1b23544c859)) (.fork (leaf 0x13225c4a889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15229c52889) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x150e9a28c)) (leaf 0x17e2dc53897)) (.fork (leaf 0xce19431843) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be3646b897)) (.fork (leaf 0x13625c49883) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec39853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1d239c72869)) (.fork (leaf 0x16629c51883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x173ee02a0)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21e434865) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x14624c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023c4688b1)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 50 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x14968b288)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235462855)) (.fork (leaf 0x11318f) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1822844f89d) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1696cb29a)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1bc33847) (leaf 0xda19416825))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x120810))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x15a6ad292)) (leaf 0x1722dc54839)) (.fork (leaf 0xea19431845) (leaf 0x79072))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3346588d)) (.fork (leaf 0xfa1d439835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d638c6586b)) (.fork (leaf 0x10f1a5) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1548f8)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e234466891)) (.fork (leaf 0x13a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1428d4)) (leaf 0x1822c456891)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ae35469893)) (.fork (leaf 0x15a2744888d) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1857032aa)) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b435865) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x107147) (leaf 0x1e6394718c3)) (.fork (leaf 0x1be2844f897) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15deb4566)) (leaf 0x1f22e45a899)) (.fork (leaf 0xea1b432845) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346284d)) (.fork (leaf 0xf21d432835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14c69128a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16224446889) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c428831) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844e899) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x16ced229c)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021fc3785f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2c4578a7) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x145e84286)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e636c69893)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x2bd)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da39452865)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x164ec2298)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219c23827) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x10213d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021e43b869) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1546a128e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431843) (leaf 0x5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ae34c63897)) (.fork (leaf 0x16a2644a893) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a804))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1776e75cc)) (leaf 0x1101bf)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2844e88d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c66891)) (.fork (leaf 0x15224444809) (leaf 0x123816))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 42 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 56 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x142e7e284)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21742d81d) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b635c698c3)) (.fork (leaf 0x15e2444788b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x18bf102ae)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13e26c4781f) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1616bb574)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1b235464859)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x102151) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1101a7) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x14fe9828c)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619c32863) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16625449883) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61cc31833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629451883) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x172ede2a0)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a432849) (leaf 0x20230440841))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17a2744d895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x14622c41803) (leaf 0x122814))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622bc4782f) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 41 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 50 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x148e8a288)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x10d18f) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232463889)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d239c71867)) (.fork (leaf 0x14227c4e899) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x168eca29a)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33827) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1622b44682d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1498e2)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac31823) (leaf 0x6704e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44c895) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ca2b452825) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x17e6f52a6)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec35863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c234466891)) (.fork (leaf 0x19626c45883) (leaf 0x124818))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(inc h 52 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x141e7c284)) (leaf 0x1e22c456831)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b635469893)) (.fork (leaf 0x15a2744680d) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1887092ac)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1be2844f81f) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15eeb656a)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14d693524)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1021842c851) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a22c448889) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227448821) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x16fed829e)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1d21a433865) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422744d88d) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be33c4784f)) (.fork (leaf 0x2022043c871) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x114a27)) (.fork (leaf 0x17e2c45788f) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 41 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 44 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x144858)) (leaf 0x1e62dc59893)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ca31452865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x165ec4298)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee19c31847) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021e42c839) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e23bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x156ea6290)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619c31823) (leaf 0x4f01e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17aeee2a4)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x116a2b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c234467891)) (.fork (leaf 0x1922a444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 51 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x144e82286)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e635c698c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2b5)) (leaf 0x1151c5)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1626bd578)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1bc34867) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1722644b889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722a453889) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1478de)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x2023f470881))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1b235c63897)) (.fork (leaf 0x1a626c49883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1e23a473869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1518f2)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d21a432829) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x18628c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 42 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(start h 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 50 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x149e8c288)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3646a855)) (.fork (leaf 0x14224447889) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4e821) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14e86c)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x10613f) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0x102a03) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15b6af292)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca19431845) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1b235c6a899)) (.fork (leaf 0x10e195) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe214427849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x181efc2a8)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ac2582b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ce394718a3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1a233448851)) (.fork (leaf 0x19a2444688b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 59 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x142854)) (leaf 0x1622b454831)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x184f022aa)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43582d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x104147) (leaf 0x1d6394718a3)) (.fork (leaf 0x17e2844f897) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15deb4294)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219422825) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646b899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d432855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14be9028a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1be17c2781f) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3544a855)) (.fork (leaf 0x14224446889) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d236464889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x16c6d129c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ba3546685d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021fc3b86f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 60 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 44 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x145683504)) (leaf 0x1762dc598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0x10f1f5))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e636c698c3)) (.fork (leaf 0x13e23c4580f) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2bb)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1be27c4781f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1646c1298)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1722644a889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1da394668ad)) (.fork (leaf 0x1722a452889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x153ea028e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x20238460881))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1be35c69897)) (.fork (leaf 0x13a2644a893) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1776e72a2)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf61b43582b) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2844e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e2344678cd)) (.fork (leaf 0x13224444809) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 42 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 56 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14267d4f8)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc21742d84d) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e635469853)) (.fork (leaf 0x13e2444788b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1578fe)) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21b43282d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1616bb296)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15222414809))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3346284d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1da3ac728ad)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f69728c)) (leaf 0x1722dc59837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b235c698c7)) (.fork (leaf 0x13625449883) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14e29451883) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1508f0)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21c434865) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x12622c41803) (leaf 0xcf597242))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1de2c45788f) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 41 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 45 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x148689510)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3646a855)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1686c9590)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2c45688d) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x149862)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac31843) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2744c895) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da334658c5)) (.fork (leaf 0xf21d439835) (leaf 0x11b806))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2b452825) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x17def42a6)) (leaf 0x1a631461883)) (.fork (leaf 0xf61ac3182b) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x202384688a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233464851)) (.fork (leaf 0x13623c45883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 43 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 52 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14167b4f4)) (leaf 0x1622b448831)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1568fc)) (leaf 0x19a31461845)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d639c718c3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15eeb6294)) (leaf 0x1161b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1d432835) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14d69328a)) (leaf 0x1ea2d452835)) (.fork (leaf 0x1021842e821) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1a228448889) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d633c668cb)) (.fork (leaf 0xf61d439833) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e891) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16f6d729e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422744d895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x2022043e871) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622bc5382f) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 41 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 49 7 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x146685508)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x10f1d3)) (.fork (leaf 0x19e27c4780f) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea39452865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1656c3584)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22e44c889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6584f)) (.fork (leaf 0x1021e434839) (leaf 0x11f88e))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d22e454889) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1566a5290)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31843) (leaf 0x87))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744a893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10e1e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a6ed2a4)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61bc35863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1151df)) (.fork (leaf 0x17a2744a88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e2344678c9)) (.fork (leaf 0x19226444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1e638c59873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 51 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x144681286)) (leaf 0x1762d459893)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1661cc1a833) (leaf 0x1b635c69853)) (.fork (leaf 0x19e27c4888f) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2b3)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1626bd296)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1a433827) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1422644b889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1622a453889) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14785e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xce19431823) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16625c49883) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61ec39833) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c62cc51883) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x151872)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a432849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x18624c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 42 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 57, 89] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(start h 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 50 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14968b514)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3646a895)) (.fork (leaf 0x12223c46889) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3a473867)) (.fork (leaf 0x1c22844f89d) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1696cb594)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xee19c23827) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62744d88b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc3585b) (leaf 0x120890))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15aeae292)) (leaf 0x1f22e45b899)) (.fork (leaf 0xca18c22825) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1cc32855) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1816fb2a8)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ce394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e234466851)) (.fork (leaf 0x15a2444688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 43 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x140e7a284)) (leaf 0x1822c456831)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ae35469853)) (.fork (leaf 0x19a2744888d) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x185703604)) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10c147) (leaf 0x1e6394718a3)) (.fork (leaf 0x17e2844f88f) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15e6b5294)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xda19422825) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xf21d42a835) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2bc538a3) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14ce9228a)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x10615f) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744c821) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x14f86e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433865) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x121812))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c6786f)) (.fork (leaf 0x1622bc5388f) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 41 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 49 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 44 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x145e84506)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfa1742a84d) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e634c61853)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2bf)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x164ec2582)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1a433847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de344678cb)) (.fork (leaf 0x1021e43b859) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3345686d)) (.fork (leaf 0x1722c454889) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x148860)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe619431823) (leaf 0x85))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee35c69897)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb4561234))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x152874)) (leaf 0x1141bf)) (.fork (leaf 0x1d61b43584b) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c66851)) (.fork (leaf 0x19224444809) (leaf 0x123896))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 42 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [97, 121, 41] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(start h 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 57 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x142e7e4fa)) (leaf 0x16e2d459893)) (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x18c7112ae)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x161ebc296)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23646a899)) (.fork (leaf 0x10d197) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc39837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1131a7) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x15069928c)) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c32863) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a625449883) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61ec39863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c629451883) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1736df2a0)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf21a432829) (leaf 0xda19426845))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x18622c41803) (leaf 0x122894))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1de2c45782f) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 41 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 50 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x148e8a512)) (leaf 0x16a2cc52835)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235462895)) (.fork (leaf 0x11018f) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14227c4e891) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x168eca592)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1762744d893) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac738af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x159eac292)) (leaf 0x1822e45b839)) (.fork (leaf 0xd219431845) (leaf 0x6a054))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1d439855) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x154878)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d639c728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c234466851)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124898))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 43 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x141e7c4f6)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e6354698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x188f0a2ac)) (leaf 0x1ca31461845)) (.fork (leaf 0xda1ac2682d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d639c71863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14b866)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a23344684d)) (.fork (leaf 0xea1942a835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14685c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842c821) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x340580a012223846010) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61d439853) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e821) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1706d929e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a432849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ba2844e89b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de33c4784f)) (.fork (leaf 0x20220438861) (leaf 0xce595242))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1de2fc588af) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 41 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1448d8)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x10215d) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce35c63847)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x165ec4586)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc33863) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1576a7290)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x5702e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa25449815) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d439865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x153876)) (leaf 0x202304588a1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x102145) (leaf 0x2023846f8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c2344668c9)) (.fork (leaf 0x11e23445883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 51 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 47 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x144e82502)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xba16c2681d) (leaf 0x3e83f07c0f51c83505a074))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e635c69893)) (.fork (leaf 0x15e27c4788b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2b7)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3a472865)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x14c868)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xee1a433847) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1b22644b889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x152e9e28e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3646b897)) (.fork (leaf 0x1a62cc49883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x176ee62a2)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b43582b) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1a233c668c9)) (.fork (leaf 0x10ea1b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(prev h 42 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x149e8c516)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b23544a855)) (.fork (leaf 0x16224447889) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x10616f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1de39c63867)) (.fork (leaf 0x1822844f891) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14e8ec)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1762744d81b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x104a07) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14a8e4)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xea1b434865) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2644b893) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ea1d439865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x15587a)) (leaf 0x1c632c61883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14227c4d897) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 43 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a2a1fcc3131d110c6618c8e8287ef0c6474043f3863239fa1f8c3191cf90fbe18c8e7a863b0c7473243eb863a398a1f4c31d1cc10f9e18e8e5e87c70c7472e43e1801639521eec3431bfd0f661a18dfc87af0d0c6fd43d3868637e21e8c1611bb90cb61968dcc877f0cb46e5433f867e36fa1a4c33f1b790c5e6d78349062e36821d8c3491b390ebe6338776875b31ac34a43a798ce19ea1d2cc6b0c650e56635863085ff31a417f419b98d2066a061cc690185030663480c081633194058439398660d7e4968b4286bb105c202435992262d544a2409181220b4a1abc13718d90d567c4892f1f150d4e7b580011ed90d460f38c6e869f31a40cb819a869b2edc5da8c6f00da31d21a2cb15162e0b521a0c7bf1a0a1ef2192cdd51bae02be0578c76863b39641788e5a863339dc73c81978f1e31bc0cb879118e10c567338cbb1cd10c4e74283011d0d0c4635f8c7282c739147218cb31c31046e716811b1c5d002e0058e3f1c5a38bc187800b06360d0c71f81631bde37fc708800b0686058471f81631c8238947138e191c1a37f41a68dec861f380c6588e0482c738bc7168de5194e379a005c34f02c60d0c700831b1be60d046f1832d1ba60c4c188831506320c74187800b224e44946b1400b801635c2187c30f1afd0c7618e8d8886330c646cb4315862a369a188c3111b6d0c4e1928dc482c70d0c18d8161065a0cfc70a8e171c0638146ff8def1be237946f38ddf1b9a36fc1a283170626367c6d08d9b1b1e058c6c643459b5e36a46d5812106890d3e1a1831b02c238a47158e19069638446ff8df1069b37746ea8ca11bad0d2e70c8e03195a38121a4c3491b160bb46c643498626363a1a2c70f18d90d0e6fa82fb1bed0c6e0b083411bc105861a1834506360c5c1898db11b6636ac6cf8da11b36363c0b08d8c868b0cfc6e04343865a373a1a0c341067e0c946e14341865a374219fcdb9000636ea196cdc705de3722192c311063636d2188c3150622369218ac319062a365218cc31d0632361a18ec31d064a44948918d60864b002c6b7431d861e35f218dc311062e368a188c3150622364a18ac319062a361218cc3190636448c8908d5e8637002c6b64319861e35ea18bc31106263642188c3150622360a18ac315062e448488f8d5c862f002c6b54315861e35e2189c3111b020c4c18a911d2236356218ac00b1acd0c4e1878d7486230c44189911f223a356a189c00b1ad10c466bb830f98d235ca005cc651ac900260048d0300150c360048d0100150c2e0048cff00150c260048cfd00150c0e0048cef0015001e0048cd5001500160028c95000d0c060028c93000d0bee0028c91000d000e0028c8f000d00060008c8d00050bc60008c8b00050bbe0008c8900050bb60008c8700050b7e6358c6719010b666348c6518fd0b566338c6b18f90b4e6328c6918f50b460058c6300110b3e0058c6100110b360058c5f00110b260058c5d00110b1e62c800a858b315c00542c398a2002a160cc4500150afe5ec800a85572f4c00542a195e2002a14dc943000d0a464a08006850f24fc0034285927a001a134c93b000d099649c800684bb24dc0034259926a001a12bc933000d0956498800684a32404001424d91fe000a124c8fd0005091647c8002848723d4001423f91e6000a11ec8f1000508e6475800a844b23a400542058f52001a100c7a7000d07963d2800683c71e8c00341e18f42001a0e9c79f000d07463cd800683971e6400341c98eb6000a0e2c7570005070e3aa8002837b1d4c00141b18d52001a0d7c6a5000d06b6350800683571a7c00341a98d36001a0d3c699000d069632f80028347196c00141a18cae000a0cec655000506663288002830b193400341838c96001a0b8c649000d05b6323800682d3190400341678c7e001a0b2c63d000d058e2f8800282c317bc001415f800e17b4002415d800e17ac002415b800e17a40024151800e179c002414d800e17940024149800e178c002413f8006177400041318006176c000411f8006175c000411d8006175400041178012174400541158012173c00541138b8e0022088c5c50011043e2d48008821b169c00441078b4a0022081c545001103fe225800881fb0c6c00240f7862e0012071c31500090386189800481bb0c4400240db861e001206cc30d0009035e185800481ab0c2400240d385aa0002068c2d30001033e1688000819b0b3400040cb858e002205cc2c5001102de1618008815b0b0400440a783620012050c1af0009027e0d68004813b06a4002409b834e001204bc1a5000902560d1800481270684002409182d20002047c165000102360b180008117057c000408781ba0012042c0db0009020e06c80048103035c002407f81a6001203ec0d1000901ee067800480f3033400240778196001203ac095000101a6047800080bb023400040598116000202bc08700090156042800480a70204002404f80fe0012024c07d000900ee03d8004807301e400240378076000201ac035000100ce0198000806300c4000402f805e0002016c02d000100ae002802b000d00a60028029000d009e0028027000d00960028025000d008e0028023000d00860028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2bc02285b50a4631ca2dac19b18ea007c6368691007e02bc020804f008a000c0188033005a00bc1768c73087622bc35980b50df62af45648ac70a9a1ce439a8c77080a31e41ce88310b5616be2d68b990f7516b63fc87f30aa6128416f452598ea14b429282ff06d116ae63784830b5314b429d8b99068a2e0a0cdc02f007e011400f80330335169e3938d1b0e5115c663688cf0d661c9a2abc82d10560b521d5c2ed10620d145be430795ca1a4425d80b4849b096c2ab419b98da2b9434880af18e6148c25d80b5915e1acc379401f807e02bc020804900a6013c0228031006600b401782ed03362e642b88c75003e10e41b584e706ce24bc5dc824d18e615cc09b8b7f170632944a98b0d18e2169a00fc571007e02bc0298045006600b400f8571087231d200fc36b09ce007c2918c72803f00fc0578025004200cc0178011001a0eac05880b505fe007c18345a7904a0b522b9cc73115e233c3598898849b2e646378573194a0ae46388c73115e22645c18b7f0d6e208c12682d48ae707c40cb857309fb2e645bf895318e613f45c145a5961230cc5a1457395922acc2058ced18f22c246198b428ae30104021819b173200fc057804f008a00c4019802d005e0bb44a585730b4a15c42ca45a58ae600fc0228033005e02bc6398523075631da2cac94b173231bc2a782b918e622bc29184a911322df435b8345038a31e416a8ced0486102c564899a8aff2c245c245738336252c5cc804f006200b4094854f0ae32efc5bf454f92962e642418bc116fd13f645784a90de6071435b82d489732c241c9419b8092014c019802d005e066c2a784b90b7631e40cd8197009e00c4024802f005a13f425c819b02522b7c0168031009e065c0f88041008a16ec21c8c7318f22e642b844fd89fa3294638853289fb13f40f8454f98ea10e41b3852d18de1e346388ca509f914ce639882689fb31cc45785328973066c01f80af0092014c0228033005a00bc27e8c75097213f421c8c74897312e41b38ca50a5a31c43c68c6e89fb066c05f803f015e01240228021006600b4017800d09fa00bc01f8045015e00cc2b981290afe31ca27ecc79173213f40178033007e15340cb80af0082013c0228031005a0bb409481f1037a31ca27ec4b9194a13f42918c72837b2b7c45786f308721ee40de86b70a9e1eea2a6cab30a990eae20183ab080d15fe2918403080e33a463b457985aa06f43dc4573807e02bc0248045006600b401784b9005a00c4027819b032e07c42b98c72897331cc45784b88aeb287416a457395be01040228439173215c617688af10621ee43dd81bd0a9f1f243e3854f05a907c60f88c6e8adf31c469988608abf1bcc68d86f08337066c639455d86d6139c17fc92f05fd156e5648ab3080d15663dc87650ed60b5416f8951120a266a0cdc19b007e02bc05f8021001a03040628019016602c4651855718f20e642dd855718f211742ab8c7918e2158c4144557904e31c20cdc0af115e066c024802f005a02fc1768ca50a6610e463a84630aae16ec63c8831173216ec63c854518e9155e5cc855705da20c42a2455798f211a42cf851c84d3071416a41b1836211fc16f82691331155663c8c75157a2b1c2a98555124e0b54417455594d2287416a882e8aa7309c6188c848a9f251c49389d08a3b31e4109851c8a9b2b2463b83990809152e13482de8a9329c46a68a6a8a8b2efc4a58345170d12ee49684ba88c700fc0228041005e00b40198049115e14cc21c8c75087e0bb425a8bc51732118c2dd854318f1118e63a892d0a4622bc25d86f30de21adc63a8bc50a2231e449687bb0fe6118c2a2894705aa07145a18213187e14822a2cc7918ea24b44ed847f0362126c53583a9187e084c2b0454390621442299c357119e1acc44c4525832a14a40f944b798ea274c6a089d0896b0104254419b817e00fc0578045004200cc017800d033632940948c7118e622bc25b84fd18f2209a0cdcc6f015e013c0118021006200b4007800d03e2120c29484c30336067c00e80c90969148e45784b6898714b463a85290a6202fc176826304a6148c2dd84c318e5148e2968c750a5224b4298803f00920114019802d005e0bb463988af096e12e421f84bb0de61adc288852198f2118c28ec57d0ad1144624083928a07092416a44fd815e16ec20183990162030405985bd018913c65cc8bbf09df252c5bf44e798ea0dac66d836689c325545bf436b86d631d226bc82718f1134621c8c74817f02fc3498c70898731e41c984811061118e22e8463072631e2254c8af095112fe2b28c7889772b2463b8479080912e625b8357080e1acc56486f2896f2acc35e86f2896b31c434980c08953182c5cc87b8894f123424a809f09920b62252cc6f032a14a41a844a194d20964537449f98e20624139449d925629a224dca711a7e29ba24ccbc5178e120e0f58c6e89032c4458982d488ff27944ef82de88f30e741cc8a6908ef30cc63c445388d2167c2b0445195962b54642444f8b423104638444d98e2167c05e826a889705040a182d8889331c41398cc304dd10c61cd839705a510be194835c87430e841cf82d2885b0dc41bb82d888574464894435386a63dda212c3531ee910861a98f72883f0d4c7b8441586a63dba189c3131d21104e1898e8e87ff0c4c74643fd8626)) (q (ReplayFast.packedGroup 6 0x15fc3dd81ad0e720e940f086350c6e0b7c2ef85e10bd22044515880f057e26744cc895512a6095453883a9034228a208acc790ace33d42b0411197322b8c4a5899d022231cc5cc88af0d66235c254872d0f7607842f2411198de07c4241811106c22f046608445022a14f217fc01d01620bb415d8c75057a31cc17ec8af0d66235c44c42bd973231bc0278031005a120c29d8b0917050aee5cc894b022631ca127c6d70dc61cb2089cb7d10620d1200ec0b1025a003401086910186032400e830515c631bc10d80410086014c0278045006200cc016802f0006009400885af18f215345cc824f006600c40218041004a00bc016804f00a602c4096800d00421a4406180c70036111c064801d060a16bc63c8b990a9a0af410d80450006044c2e1424f98ea17c42e8852d05fe0bf40f68469032a31c446f8c73115e1acc254872d0f7606b40f082df0bd20d3a08bc5e905bd044e571812d0d2231cc35988d70e4e17b463988af022616d46378445022e0aec12f825b049e07b429485310a42072c2a585dc8bdb27144dc899c8b8700cc0188025005a013c02980b1025a003401086910186032400e83050b5e31bc0f88483032e14a4298819f04a6098c29045af95c631bc34882ed002216bc57185428b5f31d42f885d10a5a0bfc17e81ed04b631c461b8a69143a155a2a1c6910b8a31cc45786b311ae22621d5cc330b85086e058857304350c1e63a852706d1086e1838b9918de02c4348804f006200b41d585af01622b8c2a180b1060e013c018802d0a9e086c639454398ea150c10d8c728a871a442a18c728b5f31e4639821b03e2120c2a783e518ee330463a819f0a76094c1318b83161e15ec2b241e5840a07943db43ab816200fc0228033005e17b40588045007e17d405883ab18ea17cc5718033005e2af45638571144216bc63945f5816a31ca2f9c04f006200b41768c73106216aa1d5c3071732252c1d58c728be331d429683688ae32b2455984048a4b148c05a8ac908090c1e63780b1025a1a44029804f006200cc016802500420bb4008800d01862b8c064801d060a0c1c2dd8c790ae207c424185c50a4a33040cf4307816200fc0228033005e17b463980b115c600fc0278045006200cc016802f0a4602d455e8ac9158e101451085f10a460c1a2f8cc750b5e17422f6cc7908c7153405a8c72825315d453440b18082010c0228033005e000c63680bf0162118c09485ed0bb62efc2684129816231b409480bf009e00c40168c6f03e2120c660819f04c6094c2f88c6f03e2120c660819718f217442988c750b7614822f8cbb90bb517be5df84c28bdb31e42dd8c790a9a31cc2f5cb99115e1ee43dd81e10bd62b7c2da854b0bb917ae21c8c748bd3152c14389988bcf1af44a486f5133a17960d6847e8bc7198c0d082df124229c22eecc79125a11741a745db97322dfc4a584d08987252c2da899d170211fc0e282430cc60b5225ac5810acd118e6368463087231d2231c0b118da04a405f84c30bb60114021802f006600fc63c80410b7615345cc800305da118c2348c7315be22bc37986f10f721eec35b81e103620d3c49382d50385118e01780330b7615345cc8c73125a2b7c0208043007e011400182ed115e06f423184b50de21eec63881e1187a06c453545db9732252c5df8b7e898731b409480bf009e00c40168c6f03e2120c660819f0a9e065c26145d998f2167c28e434f98f229c453583a9089e1584667856a833f008c010800f001a03041a780c90a82067a058cc6d0bb231b40948c730bb631cc418804f006200b417680b117321512058cc6f03e2120c29881970a5202c22edcb9912960eaa2ecc43918e9175e619849b094206bc16f45d5877233641dd454b835e152a2e9c2df08fe251c482899e8aab0bb456f8045008216ec21c8c7310622e6463988af0f761fd43fc85548ba331bc29684828b9f31bc0f88483032e33045e084b8899b427c26690a08b9b1f343dd4591a1ce164487445cb93b6343c4ec45c79796316a2e2cc6f03e2120c29881970a520e4c2888d57143e170e4968a688b7f26b44dd899c8b6b266c6a089988b5b43dc18590f8803f254451189051205006601f80af003e31b400c8045006600bc2ad80b518e5169e29180b5159233b42054019803e31b400c821b18e515fe2d38c6c8ae331cc10dc8af0d66235c44c41cb839607443db4019803231ca0cdcc6d0fa61f3c2d340c59732252c2bf40198032007c6368691015e013c018802d115e1acc1f28c770436006400f8c6d0d22013c018802d15ca03140cd804f006200b463781f10906065c66084990161066e63c85bb0932066a10dcc750876328c2a18c790b762e642b9889918de07c42418d31043614ec6388b8304c62c3c2b24543807e010445780450d661bec39a8739016a2b1c55e804f000600c401682ed106216ac41785750b5a2e643dd419b9732252c5bf40c598da189c2b840b3906220bc16a40b185da150a00cc03f015e011400c852318e5006600f8c6d007e02bc02285bf007e02bc010800d003e31b4348819b18ea030c0628019016602c421d85b5006600bc55e8ac9158e15342028c79073a16bc63945bf816a31ca2baca1f0ae916be3488041007e013c0228003006200b417688af0d6620c437d87390e6a09342d785a998de16a40f645b5807e) (q (ReplayFast.packedGroup 6 0x120c0cb81950a760bfc16f82550a7a093c5a28b0f0b42147215ecc6f0d660af41588898857b31bc24185d10a760af22acc5b504a2072c08b82df0bc624142bc4521925a030a128c2ff022e0b7c24d85e3049e09443dc4511a13e42845b28b6705bd04a64968c33025112ee55980c10975111e637819503e20ac463986b311310e8e4578c72819331b4156813c81871c0425b40c183e212640cb85110d16007e09e8c6c80332e6429080c118e600bc01680490036148c01980530a420dac064803f0086156c00c8041008a000c17688af074a1ee42238111035a045c16f8181003e31e40618c7718f2084c05f85810462091c2b383a30a85030e019801b0a4202fc01784030752030c386849a8a9f22bc639454395ae126a00fc92f006600bc17680110a8620c40598481003d150e27e8c768a430324020802f007e011400d804300662e642908c728a4731b46528136888f156c3388c77088e13f2290c55b115e044463b85e709fb101c67484028193032463940c1817e006c0298025004200cc0168011001a030205fc0bf0d2231b2181d00120290aee5df894b16fd096e833830320d1090e5df8b86843743cc10d40c9805e00cc01f80450036148c201840719d231da060c0c90181067e00d80410086014c0278045006200cc01682ed0a86067c6398b9918de12a415d88af173231bc2a7894b16fe2df45e081c503da096c63888cd1132067436b82d5048616d215dcc7506ce14ec5bf8b8312a6071416a819c833f067c02080430a860aec63c801b007e014c0278045006200cc016802f05da094c63943058afa1592129cc6f0b4e148c636859519da31d420583670a762b2427e419f98e6000c017802d006600fc02280410086006c15d8c7900a60c141b585210ab62e6445782ff022e094c638819f0aba233405f85590d7a22622aecc6d0d22030a0cfc253005e00b401980310092006c029830509ce013c1ab81f10d22067a2acc92f08060ea461e8a6c84a70114020803f00862e6417f8003005e00b401980310092006c63782bb18f2014c18284e70a4231d41b3853b0ab6013c1298ca518da1a440614253973231e41ab81f1074a065c1318253035a0b7c1278b0f0ac215a46758c768a4331cc291852118ed0c160178033007e010c00d8041057631e40228003060a31cc2a5cb990ab6252c4ce89df115e0bfc16f8c77035a148435e86f48a870aec63c85bb005a00cc029801b18de09a415d8c790082010c01f8049008a00bc182854318e631e45cc855b074a06b463b85211292267423f8b99115e04422a1cc7918da04dc6528c7318e231dc41485810732150622e85628a7f24a41218b488a430e64201430598e6148c201839918ed0bf60f281cb1691074e0e98b4c857700bc016803300a6012400d8c6f05fa0aec18282bb005e00cc00d802d00a6012463782fd15ba09a2182cb9915ba31d41b3853b16122e0a15ecb9916122e0a15dc02f003600b402482fd0d220af4061852105da0aea061c01b00a600cc01680250042004400680c301931574064854106091486176802f005a00cc018804f00a6012400d82fd18de150c13440c78b6a16fc063801d03ca0b7a15ec2ed005e00b40198031009e014c024801b05fa1a440958521057a173c63a452198de171413442fd98da04dc6528c7118e6209a134cc750a5a0d9a058ca171442100a00dc0b10ae62e6400d424f84aa14f45a4424d8b5a43f210dc5ad21f5066e2ea8c76803702c4571801b043601040278031005a066c63c8c6f05da16ec63988af0d6612a444c81e1033a070c241854f05aa31d44a9853b16fd078646b8c72833702c4176819b057631cc63a804f006200b417682fd0b5620c20cdc0b118de2b8c0278031005a0bb42a18c750ba214b40f6824d18e5006e5cc801a825b30bc6128c848037006c058812d119e31ca096cc73008a010c01f80b10d2204b410d801b049e000c020826903c204441d281ad05be095417687bb0336045c3dc8a71034209445c1445392a62e02222c4570bb109a600d821b016204b43488041008a11140f0811104d231ca222c8cf18e509a60228043007e02c4348812d0436006c127800300820e940d682df0a7a09540f087bb03361ee429082ed022e111463c8a6b14e2113c0d082511692114c63c82690441114e61e8c7084d331e423484530ad233ac63b425184a209a2222c4450a7e233c639453f8d2204b40f08110888b1a44096824f022e11142a4434f869e1cb2290c57f03c2148229ec28505222662290c7c70f75111e3348558888b1a44127825505be06b463983a5915e1acc37a425584aa095c4cc424f8dae1b8c127834f9a161cba17fc8af02210afe5848c350f0a2d0a0f0c6d50dc21cb208ac47f12962672088c7bb03c21ee2063c923050a00765a28d571691006e10d80b1025a1a440208043007e013c0228031006600b4017800300420bb400680c315c6031c00d84470a7e007417f8c790a9a044408a82bf18e504560168031008a013c0218041007e02c4348812d0436003401080c3018e006c223853f003a0bfc63c802f006615340888c7517322b8c637800303e2120c29a819f04a6098c63988af0d6612a437a87bb035a078416f85e909360ea408a42018ebe1ee208bc1af022d078e10081e30f6d0afe63c8b99115e1acc46b84a90dea) (ReplayFast.packedGroup 6 0x31d41b583670a7624bc229819d05fe31ca0cecc710ab60674694878b0392156c08b823f16162d3429e82df034e29b20e4c2d50cc60b7c63b84fd12aa2674132899a833b156c08b819d0ab631c43478c3d14da2d0c11f81c8849f2c3458582d48393072416a42498ab6092427e8c768403254c4cd41c586ce31d2058c0b1005a03040198041008a014c23c820118ea0dac2738367179224bc0e28783003a2e640f241c5973200cc0608053005a00fc022802f0092006406380430ab611e42af8003038909167658ee0847b3c5413e8f16840300fc022802f005a012400c80c1018e00cc021855b008211e45cc8c7709fa044412441e38e6a04b416f847f124626841428b4c81632e64058412d8e721cec09640b198de030400c804100860124029804f008a00fc0188033005a00bc176823d016231c4100804f008200c4024802f005a00fc022801905da00cc0298043018208f40588c71018e1a3c0f1420198ea0dac27383670a7624bc15f41e3848a072c0f182010ade078428e4245915e31ca100cc710f0a079441684c2816331bc0638479088e072c0f2824508f2111c0f281cb0ab6157c2da83a30162066410082d4848b31d41b583670a7624bc00e40b181622b741d5423d805e00b402480190182031c019803f0086014c0228003047a22bc639423d8ab6157c0e2c117186602c40e28d17034e157453941c59866175c5368add125e0daa0decc33143a24ac09dca731a2e29b2063c13b18d9030600c8041008600fc0228003006600bc17680c71732153c0608111037a31e45cc854d08c62b8c2a787b9047a14fa0dec1bd18f2153c2a68c6d18e207145cc8544838b10e463a40c1805e00fc02080c70066010c022800305da03041228b9905fe31ca0d8c1170b6a2b7c4828557034e0b7a061c5b503622b7c06141bd888a31e40de846318e62efc12841bd98f215342a78c73037a31e422b85d8837b31b45cc85b50f7215140de80af0bde17ac0d38199075a0b7c34b89050bbe0b5433e8765074d06f65e2892d15be06c42da87b918f21bcc37881bd0d6e030c16a81c5049e2d0c109857d05be16842b381a90752126a222cc750ac22b8c22285588ac310e4636455d84aa0b7a222c44518f108f608b823f12a6266c482823d05be069c538455998f21534231854f18e62e6408b855d0f720e9439a82df0ab224144a9899a8ab3156416a455d8d16068424d45598f1207145db824e8a7f06740e182d4896f24b45e284b681872414061855687472ed429f424598f2153c2a683a308c62e645718c710d1e045c6388c3d093629ac0d0824505aa070c3dc43a398f215346368c7317320e8c21c8c748493252435a899d0dea1cd423f423f847e09244cd43a3915e31c456f85b5074606c434385570ab231c4411455985aa1adc33186f28aaf249c11f8a708a8b30f456f892d036229ac343847f129626720d8c11703621bc229bc92d178a2d3a292c575093914862c2823489b3136464140c7818e31ca28ecc6f03e2330424144c3986a120425dcb471a7a2d2a1d1c47f1296267208acc710d1e2b8c08a8c71143a155a08acc71186e29a44958556818f031c6388826818f31cc0638c75005e00fc020847901820114021800300660bb408a836115c610e421b83a3173204421d1cb99119e1acc26182df08f21eec3fa87f907460e9408b82550e76147425d85528a3b29cc50e80b2822b031c63a802f007e010423c80c1008a000c01982ed087610e421b8c6d0abe14943598abd158e288437d87390e6a2e6408a44c3834e06b439644bb861a31545ee43a388f21eec3fa8abd158e15c463b839d02290d8621c8c6c856b434418490d2822b233c08887bb05be1fe42a98115178624941d18c84822b154c62d8c85150e29cc48f80b2818f00bc0208479018200640218049008a00cc01682ed018e000c15a8c73173204443dd87f50ff2189c57188cf0d660d8416f892104a22f2c08a8abd158e15c42a98c8514420e8a15acc6d027a0ad463988990d6e2e642a240c7818e31ca23cc8af18e50e8e5438a7284a3189c57188cf0d6609441b0c1a7035a1cca158c76705a9094616f847f1242252c4ee40c78182010401f8045000600cc01788af018e2b8c05a8525119e1acc55e8ac70df631dc39c8735073a2e6408887bb05be1fe4490855314e62a1c64280090b8d031e0608049005e00b400c82ed18da04f415a88af11321adc5cc8544818706a416f40c180320104021803f0092013c0228003006200cc016802f05da31bc06480c1018631bc064800304a231cc63780c90746000c35980c705622262063cc6f01920e8c2238ae303e2120c24c819706c212ec1d281ad1732031c49684b684a331e45cc854d04a206540f685290a6e31cc25482ff0985094663783a315c6094465f81ed18e62f1c1b083a5035a14842ac425187462b8c0f8848318e612640cb8361074a06b42908250818731d406183a3057a31ca061cc791732153422940c1805e00c401f8c6f074600b402480190192013c022803305da118c63c84470a3a31bc064855f18e631bc2b88c7715be24b423c80c1055a32fc63681ed0d662f1c1b080c30df5147663a8c7318de013c018802d05da20c42d58cbf0b51114e6398c6f074a06b428e8cbf03da14b429d84a9033a070c16a8b0b08a5147663c8c6f03e2)))) (q (q (ReplayFast.packedGroup 6 0x2e0a2a2d0c7177243221bccfdd06f23f7a0f3c2ef0736079a29ecf1510ea3c5a299c4310836102a298cf5105723d3a297cf231e4a3c5478b8f0919a63c0228ecfdd13ce3f7a21dc52f178e31d21f0c0330c5631b21d4cb93075107be0f78c6e857731d4190843905750f66174858f09190f46638827504e10e26208843308190da629681b909fd0d2e4ac860313350ae6639834b0572234c637434b91ae31b21a1c439087631b43478726863b31bc3c6803e863706040204319879231da18ac36918e90c4e22e85070919058617685f682373f741c48fde80170c5428e831306320cb473a831d07b20f44005816106360d0c72a8e431cae380c1a5811b1c0a39143658dd6823737746f8811b1c0a380c7228e431bca379c08c86ff18d9046e6ff8ded1bfa384c712811b1c750f461e88e0d07c2058c71043d987c2058c1ec8e251c7a002c72b451d9d263a7218aceaf1d5a147418a8e9e8a3b0cb473883f708260fae7498e9a865b0fac28e83d71c7a0cb41ec8e268a3b394c1eb8e371c5a38bc7288e45196a390a1ebc32d1c4638841a5833f862e3822196c31707a2383a18bc3d70a3a14c4196833f09a60c5a298c3251bb514762238dea89a714742698c6d1b5218ac6d5451d98ea14742698c6d1b5618a46d4451d98de36ac0398da889a736a40198daa89933d740038f5e89873e5c0028f9889373e9424d8fa5066e3e9a24dcc75129e3e9a21fc49b18da416c21f905c8937416c571905c88ff42f45cd90be88f34424186910a87bb4444004911287b30f4470983dd088e0c6c6f743d187b211e419283d088f3111c6f6426b84d631c2231c18b03ea07ba229cc6f03f2017c24144479bca02fc6f344459c8639143a6874705bd07ae7eb8feb1fda3f747ef8fd119ce3f1a0f3c0a30131025663781e7012a07aa1d6c2fb05b10ea65c18d4516f90e9e84f84d321410e8e35885ff0bed0d9e35786b105a90d86637803f03a21fa217ecc71031a025a139c27318e10afe03b807b04610af6043808104610aee63a842d05b20184273428596022c0c16a425380ce0d8a128cc6d0e5604b4124c73705bd08fe107821105a50886651823483cb09dc0bc823683c7161c13d823283c3084404c41cb92be259416a406f81ca31b2019c03300de31ba0d7c50908be12320d4c4c909960b620cfc47508e60b4a09ecc7506d20db464d8ae318d904de4f989fd05bd04b6636872b03521c9a064c57b08ba15b204bc27704e101c6135826f012e014e13c82d8809f1d243a58c8480932d5c5a98b5116aa0b7c3a187451909011684f8b592141010e5c8895316f901061188c9f046900fe3f28c6e806701c43168c74806331dc1e6858305d60eca017c809100a3212016cc6f18ea09a429685d106c6079c06b801d812a0b6200dcc73105d00660188033005a00bc1768003007e011402780530086010400c801d003615cc63c85bb173231cc45786b305fe12a444c81c303c223242418c7104422ee45bf8b8312a62c3c676853f05aa094c37d81a3034a2b8c39a8c7705be160425085a10ac9006e00e801900820bb4064801b18f216ec5cc8c73115e234c254889903861adc16a8953176e2dfa00dcc6d009200b40178357003604f2064cc6d003a31e400c8049005a00bc1768c6f033e03240638c7118e616ec2ed8b99104a208c16a89531aaa2df2089c95105a9007609b801d018331cc45780c0803b00740298033005a0bb40968b9918de06bc5cc894b022631ca0d7cc7506ce14ec5848b82833b1ad4554412d98de04dc00e8041008600fc029804f008a000c0188033005a00bc176801104d231cc457882718e2111c0ce81af01662e945cf8947162224a40968ac9156626442058a21120504b61d2812d0396078a0d7cc6f04d231cc457882718e2111c0ce80b30d6622bc588892905fa174c39a86fb035e06f20e9c59118ed04de017802d009200740638c6d026e32946388532803b2e6400e41cb83a62d0a058cc73104d007600e88af18e5007600e80c1016104565478a8905bd03164a98b1516f9030663986b3119e226200ec0b1009e00c401682ed022a00744578c72803b02c4060804f008200c40168045047e07940e58447018a0674496801c847f31c44138c72822b04544578c72822b31d408a82bd18e507262eb86fa8363242c0d3c58f0769067663784990a6204a665f81ec818300fc021804500060bb406088af18e503165da80c4818331cc06080b281872d6c5af8c8481831acc09f85d30e6a2b8c37d81a7025102c663680b1087231d2058c02f005a01140248041003602c463780c10fe631cc45787ba8183010c02082ed005e00b40018045009200fc00d80b118de0aec6368c73115e0d843dd87f50ff202cc4a3843f124e28742e589e108fe030c00c8ac70aaa154c06040c3818606c437840c1835629ca058c0c918e231cc41340198082010c01f804900a601140018033005a00bc17680190182031c0588b990a9e06740e4811104910726273811118ee13f456b8558833b00bc019803f008a010c020802d0092006406080c7016231e4231805300060674273854b18e50676637802f006600c401f80450086010401680490032030406380b118f2118c5cc855b00a6013c00182ed033a00bc019803f008a010c020802d0092006406080c71732153c0888248833b) (q (ReplayFast.packedGroup 6 0x18f232dc60102c106c60d88c768cb3180c0b0465788b61164169465582e606442a3465382e606d42a34651921216aa327cb5516ae0b7a094cc6f0252120a2accb93170d117e22f85588c9b05fc28c82e907b233c4245464b918622942e0464985ba0b5a023c04701d606dc01e464798f215f410b85628c8b063c2a3464383ea07e416c464181560ed231fc57b0ad918f619d833d05a518ee5828b0705a918e658289270b5510fe851843e8c6f4204848441fa0ee414c20f4635a062410a2f2d0092045176e804901c8bb33f8c7fc435586aa3f322eacfb71f9913267db8fd28937132424d45d39e363cba2e7cf1b1e6916f62de8f048b973bbc78245c99dde3c2a2b4c5691dc10f8e1f18ebc8b8f3a8c75e453187c63ada261cea31d6d105620a85db2065105620a85d9203d105620a85d5201510561f885d31ff50fc61df85311fc90efe1aa84c31f9d0d561aa83bf07e210547c0435586aa3ee21dfc5c7077e173c7a345c78b8a172c79845c58b86172478e45c38b7a171c78345bd8b7a171477845bd8ad2170c771456987f215a476643f987c60fe475c43e3856a0f8c752447f979a1e5a23ccbcd0c710fbe6278794854b16f41524317862e17921a4c3171c660d2423f8e4a856b0c5c1f784791c69074e15a81d28bc30ad42f045dd8bba1782319d09d215d18c684d90ae8c5f4274856462da13642b2315d07d2119188e83e908a8c3b412c212461ba05240fa30bd02b20791856814903c8c23400480b460d9fb23fba2fbcfdb1fdd17d67ed8ff08be70ffc7e143539e760d4a2f7cf3d06a517b67898f268bd73c4c79445e99dd23bea005c00b1db1179e0058ed68bcb38cc1f743178bca0c5c70545e59c0e387a1eed10107b9104e87f83dc87ef440488243eba1fe4412073c0e71d810ec60738ebe8017039c0058ec2865b0ec475340e78bca0fac20983f701ce0cb473945e587623aaa2f1c3b11d510f7688183dc849b43d412641d3a1ca074a2f0d0e303a5154e87085528bbf437c2a942b5a1760ad22eed0b90569134e85b84d2888f42d4269443fa166111a212d0590849108682b842084b7415412d843f20c1096e12d906c8bb7406c2ecd0070bab3fdc2e9cfe10a633f2c261c3551f690ffe7c383fe87fb3e141fe43f39f060fca24dcf7f07e10d5620a849b09863df41aa8f8c8987130c7cd449b89363ea21a9cf4d06a50f9e7a583e687a73d241e944c99e8a0efa20ac5cf082a13247a185311ea513262648f608b9f3cb42e5cf190b933c0c2e3ceed0b8b3b7c2e1cec90ad33ad41fcc3e31d410fbe724834887c711fc2b483f907de39ac72383e28ad33a4c74a447f9c6211e67038e1a864b366c192442b9b320c921eec42b07ba11e488743dd87ba445a215c42b08fe11e4886447f87ba445215ac2b5219e11fc86242b5856a4362269c4d3219a11fc86144d3856a435a223c447219611fc8604447856a4352212c425087e4192212c25b20e11086210843f20c5108612d906e883f107c21f905e883f096c83543ff87fe107c1aa8f94883f130c7d143ff89363ec21fec3fd07fe0d547c943ff89863e821fec49b1f5d0fce1f983fd06aa3e421fec4c31f3d0fce24d8fac87e30fc41f983551f1d0fce2618f9c87e3126c7d5435386a60fc42988f5a87e313247b443e7884a0f9c2988f5887cf13247b343d388420f4c2988f5687a713247b243bf883e0efc2988f54877f13247b143b187620ffc0738e6f07e50ec67498e9886930d241fe83f107ce39b21a4ce931d2d0c961e98447064a0efc1a483b109a5110e5718c6d08862b7c63a44d192aa256c4a584d1080501c60388c7083c30bbc05e81e082d70bc40df818f02d513be000895d1252240a1d1cb9909dd08865c987750f7d079613b81790442079204bc2ed0745013e6388189012d01265a88b53009e012225bc4b718e914ae2dd8b7e86b30ae447141b3800a0d62004c52b001210dc2dc85c882f70c04265818b03ea05ec0d9456598f215a467685648a47148c06345c1913231ca06fc2fb01bd16fe3f48c6e8ad715ac63c45af90c231c22d6c7ed18dd0ed61da8c768b57000448145a9800a25122d3c9d118e90c3618685c08b43065c635879285af000416b459593b631d22a3c2f102d50ece1d98c76876f0edc63b43b9877231da1dec3bd18ed0eee1dd8c7681330bbc04c403d85da00f20f6c1ed18dd0c2618081b285970c242a341e983d231ba044c003011109b61368c7084df09bc6384007800e0b2a138c27118e10d961b28c748b230c3462a436d86da31d21b1c36318e916160048c5a8aff2fe463c4135826a31b2099c13318d9158e2b18c788af31cb463645718e6231b22a7c72718d90fa63978c6c87af1cac636433f913231ca187c0090b91039e1f480e71c9a058c7218e451c9e1cf47178e331c3a0cfc70183111c09039e2a783d71c5e38b418783d71c5a153c073833f1c3e381c1e98447064a0efc1a484d30762366464b8d9a861f386470e830f067d039e70180e71c0915be8168115205d0ce6198833905a5159e07780ed05a5158663781bf031e0d421d2c60b0749157663682ad00ca04ca2adcec50ff63b1a2acc46105a504e609c8c6c8aaf2edc2aacb831a862dea269c4d31b590f5e1eb8e3683a7074c876455383a643aa2a7c3d71c710c961928dd8888f111c6f4454b9752) (ReplayFast.packedGroup 6 0x11bc18f4651944619423abc4dd0ead1c463888c6e862f109c18b45c78bc6171a3d6c96b12d20b523d5cc330afd1ea65cc86d08f4f1814327446b88d611b416947a598f2067c2b147a380d60d8a3d0c60713411b3e23586ce8f3f411c210451b8a360c323c9c6d105bd1e1e5848c7884bb097416f439396122ed41c940c780ce031a314c46508ce0b4a2fcc5f902c110ae21c840e870710ac311413987061e1c641407b8f2631da039c0730c5231ba00fcc6d0272326c00f407780ee01ec119479d95ee2ed42ac4731a06a096e398904504b51e6e457878e84df00a40108c7100a602ec13747999d8a083476347978102021c119408380fe020c11946838fee1a0a3cac82510460b523c9d02d079e40ba0a7ce451c86053c37e8c6c8eff01fc3bf479198e622cc3c7c33f1a611e1e7ee87871fbd0e0e7ef8fdd07061e2e28e8c748f133f746738fde870f0e0c1c38c828f0f279c1c38c748c6b18d420f478192de3f7a089c95702251dfe04182308efb105c63b477b976e2c345c1435f976a0d7a19bc337129e31d23bbc60b117a1ee23bac0f705b11b8e7848f1e88c742a422341eb83d61b8a0edc46318dd013602681f903b5014e13b80528ee70e642c0856c8ee331e42cf82130ac90e7e50a8a1905a90c7e1cf82dd063e1b3a297cf250a5e3bfc784476f8c9e2d2a1a7c34f18d91dae2c4869905bd1366559860b0de90e9e84f90a1074e13623abc4db05b22d943ab47698e5e421a3b2c52d06a11d8e057823082df2074413816e8ec301b4134475f969a349c5a3474f98de1d3c3aecc7518de018c29681c500ae17423adc0610a4505be0b78c70887707141b5843b125e2d0a0b7c16f04ee01023acc177045d1d5e00182de8eab24ac2d54651960a19423a9cc73104e09b66388271194a09b20f6cc6f03da32640f7475182e60a5c117474f80da00b2328c9510ca11d064aa86d48e7f2e645c3429f853e08ba39ec12918e10d5e05483b880f30d5c03c81328e7731d428e8fe68e73106c1ce867684931cd412443d78c4e0f5a0a3c145028e320a0c3c16f030e151a2a0c0fd05b10f8663c857b0a8101ce03983e118e91cce28383d885cb0b9424546c78afa1b1a310c6c30c42196236dc581076902b605c80ad09051afe31d86508cf72af45638c848a8b151435f461d8a8a19ea215c6db0c39107e21586db083d10fe2a2843e84b71b6c12d45e38d46178a24dc4c709350fce26383f287fb131c1fe45f3898e17ca1d8c6a307610cb6351832c87c70c9435183e281cf1a8c07343bf8d46131c19283be86ab0c9435184c706a916f635183250b79170e35183250b850fc619286a3098e0fc47fc4531864a1a8c29845c5864a1a8c2e28f2e8ad31a8c192856887f31a8c19283f8856b1a8c19282b482c71a8c19281628bd3002c2f445dd8a8a17720e9c54503a517862a285e089a7151426944478a8a111a315c42b0c55188e215862288431b6c21044258db641342124731885641e2397c42b20f51cb635b86b905a91cae563859085d70bac63b47298d6e1ae41a241938326151a393c2d903520b9c247472385b206a4172848e8e3708f4791471798da054430c82508e2b31b407281388e271f0469187ba8e2307a466381f08e1f3c541478f168e1b0c9c19582d28e0b31dc055858f07651c0663c88268dff209c63846fd9c8a1cf472146f998e6209a378c3250d460fe412285690ab63aca377c37306ea320a376c9630dd72b4c55445fb8c2617ec0b046e9814a09e411b46e7832a07ba356c58f0d591b96639833f0d8602ca371cfc918ea3fac7f686e186f23f4436fcfb31f751b767f38fe906f23ecc2ea46d9849a177c10d86d88bcf252c5c0434b97222e12005c6a30bce1b74758860f0696002a36ec3b10015183e3528e9e885741cc5879074864b0c94307842a898f131c63b46dba0a22b2482746d9a20e0f721a5c32d01cd0996301834b04ca267236bc52709fd097612e8b4a8a9f106c207405b8af205942a740198032016c01e46d597322e1a369c2e10d9d1b464ce826513351b3e17c82d6850f0a1c12b8a6c8d9b03f41e782d884bb09745a146cb86fe0b62363c59f0ad91a0e3f982de835729a43418a7303560b7a35fd0990c6619ec357d0a92156133484790928d5b02ac34d46ab9d8a082c76345899e2a21e478b43498ab63acc26143178a2a16241864163862e058c1a446a99f763f42353cec510063b1a352cec503fa3b1a351ce690302399a2d6cc6f0f062d2c10285ac8d43420c849469f90fa0b7a345c3eb08250c76637831d0f1a1a2a34eceeb1de51a6e0bf822e8d333c5443e8f168d2f05fc249469597322df2349c335065e0b4a348d0052019131e7bc82eb1ef5131626384c48d1b29cc0d58a688d17059c2d64689a04a40e2343c43918d9011e03580468d0731d44908a73050e1652340c41b080919fe84b90a88cfb0c6416c467b8bba111c12685df07d6086c20944c5898a320a33ccb99176e2dfa33bc40919c2101233acef31e1119ce40587b68ce32e644ce41858c1226740c287ba8cdf2e645bf45fd8bfa0582336c5711a2e0f5a335c6070e6e1be2334cc6d0e6a1a142bc46678b02158a332c50906d1060e3058ba3133505b60c1816d0de9198e07480eb05a513be48784ee8cc305c43db426f84da32fc137465f8cb202ca32ec219042e))) (q (ReplayFast.packedGroup 6 0x40321bfcfdd06fe3f7a18ec6dd1111097618e825c8ed70a2c002876a9147001422246d98ed2437436c48a19e660f4a36cd0972152111c36c415982b2320a182cb0f16120c121a5caf7069516b6497836a84bb16b412e467f961e2bdc28c887a8c3b18b43b4867f0c39227e26d84dd05b11fce303899c8f7b2bdc5da834a8e7f1fcc3b687bc8ab32bfc2ac421d96121cfa0bac21d02e922764ac80b286ab0d541df85d911370de47d9442388460c3244cc5d50bb1225e63c8399109922566398826912731cc40e44c7a11e421420f9093098d224605d82d8911f05dc2a3473f92961cfa446c60b173204423e8cb930fa1131e85584c6911730a4642487f95ee1562397ceb10e5e31ba435c92d0f9d1cbe298872e90a31acc35e887e9067134c36c47619722252c5c3472f8ab6091236ecfc918ea3ef47e886dc8b0b2b842c246a384ea09ca32ac17308d90a2e78a828b1e2d186612486550c3215c668b85708bf317e416a45bf82ca05c42df466798f20e64333468b85f60b7a0c6c18d0611177e1aa85d88a8b2d745b18c84898f134c2f085df049a086c345441fa11e424c41944158bbe086a1cec7610a890c961ce885110d61cbc20f84c7064a1a8c20a90428de321ac42886f08c3b1d8430e45d9873a1762308c39d0c210c0e1ce830287c721441f1435590a221ac1aa45bd90a221ac2de45c390a221ac2e1453190a214c22e2c85110d617121fcc85107f1058e4288162848b21ac12245e990d617a2005c86b00163ba477e424d8ec2093210dc761043522261ce8ffc910f21ac773488590d63b92441c39d1ffd090e5c88aff1296090a440c19706bd15ae63c856b19a2158a43fcc6d0872100a43ec405195e10323c1c78316ae1aea3e7cc3d0f9d012e025883e90f705fc2be848c87e3159c20143bf90d60e7442883bf0bb221b41f846d98ec2178436c4877847a3bfa43acb9316f921ce0558c768ad321ac4288531048a183c2b446139612155a2fec6130bf9173e2e783d2814f03f405382d890e3021402a877490df05fc41d486d9f8e1e247e44761a1de30fc878439d9fe631dc1ce8ff48a5f3c3c29746f78ec231d2343c6f71a0e1bea147c3110d661a1c27e428b851e0a2c16c417582ea1912435cedb04291c6e6388f011e1a1c6a414cc790af60e642b1421598e620a410a8c7087c331e42dd839907c1124624a8cbd092121a60aa8134908740d4421486785720cfa41bc769212d1b8e41b86e286270ba4189486583ca0a42431c5d309352186174857b09290a4602982d9015208da12bc25705221d7a371ceeb047a3bcc371485f8afa08d214dc45d0afa1a5a12cc25905361d7a42ec40b19ca102242dc43901ca102a423c6bd108d16ae16a839f0b551df65108a170efa102a0b5c17702d5216663a852d06660d8a42bcab31592103242ac85118da38b437e83f890a7014c13942b5856a214670183111c09213e38b8fd4909b15ec22e83e119a215aa34bc5090d2d212e20d80e5081121264a9895905a90ad615a81630dfa38ba423c8af067d1aee5a48d3f1695129e16c82e7094d196e35d865a908b0f4c78f8f329087096c8414081876a02041de43d38e5e0f4a24dc72f09350f9e39783e68bdf1cbc2f743538e5e0d4a1dfc72f077d0d56397835487e31cbc1f846b58d6a2acc554484188be141c27f4545a11e0ffc84b85450c66420c30e907f008a42a241fc0ef00ca00f22bbc577061909ae034807504d5187e019861f06a107ae7eb81ea907b05f426584928d3b3c8c297853d0d3920ee2c7822e90733b144058ec686c331bc31388cf06c120d65a18d4f168920ce85290a7008a41fc31b47f7a13e42845b387f68d973f747ef811b0d951f063e08d090f7d20b6408831a9057001416f482184ee08d240fc235046222f405786f2813f027c24a48178c9e24945a6481598ea10b42f8481184f609d4641401f8176007a407c53f0de509b66388277031a09b2406cc7506da326c18a47fd9fba04dc7ef474998ea14d403683628e871d0c3a485108e5f3d0445e8f3e81cf1cbc07387f91d75039e0738ed28ff33b147638eb319963ac23fbd09f0eae428229dc53b176a31d23fac6b90cb51fc61cc8680816f08bc05b823088db083c23681928fdf02ac14b87ed845e1fae666822c80b71a3c02d47e981aa03641dd42f585ea0b5a3f3c95515ee2edc5c88b868fcb31e41d086668fc731bc0dc83508fc31b0436182d48fbf31d4036843906c5037e0fd81f71905020e16c8053015201de041879700ee037a3eec4390d2613f23e4c3210f911f6650e849c8fa72efc5c347d18fe61db43df407395ae110c203403380e600cc63647cf8f1a2edc5a147cd869a0d423e4c41708191f1e48481828f2706b43c947b5846a328c11b47b39e2a0a2c78b47b198ee0eec65183bc8c5716341864623976e2e1a2f6cb9316f917ae2f685eb1e2a3c5c7868f0119a63bfa0d6c6f5035a1bca212c4250c550fce212862287a70f4c1f943b187623b4a397c0e71da918ae397862a87ff1cbc84443fd87fa131c1ff8fc48f5f0ff47e0471787fa3efa210d049084114ee5db853b18dd10ee273843a805b1d7401646bf82621afa369cbb716121b52367c32f072e1b4a320cc770b1e190232ac14d0e2d13be57d84ee8c73287431c464b836a1952237c64b18e50cc619886ce863f) (q (ReplayFast.packedGroup 6 0xf161e28c828e832edc58487408fa731d429382f906c50c961929004887f18dc21f4345868a2e643e943ab95a60eaa4b9d03704b50bce63a836300ce19241694061901a0714030806705b20bcc1694683925a31d224ec1ad0d050e4656b849c871b0b84246401d80ae00721c5c27704f20e2c1c6839105b10dee1bd881092e306240f9496f83ea06240f748a598de06e429688a492d30a4c11a4077852e014c03b81790081259e637852d00da1582270c4e112cb35545be43498bc631bc7598ebb06911a76779871b1e1e1a724b1c7fb040631ba0c6c2d900a6063249fc56703c11f0e3058ba30f85241620d890492772e4c5be449b9e02126a2a2c545213d236663680bd11b120fe169863d107d1a5e22a81a90d2d0e8622f893e813300341d080a301311aae7628ec70ab631bc355893a92c3085440e88b084cb099416f419d9566285c0ce495f98da01b429186fe92bb082c3dd48a583f2018c09446b586660a3a334ceeb18e23c0411e88a48a0b008401180250575132e22184390cd1123e0be84cb091d0f7608986b4853b14142d9829d07b9256e0be822c92af22bc4a7c60b0f7525160bb8040828f133c26a8146813f027c2464933838a035c1b1428d85720a32209c1891265052e6388c6d055a084c13780bb0b2e04d40a58c8286e30adc187436f85ee0dc41b7440580a60e0440841f38372190c0f9437f8cc6101209ec92f0279046e45f841306fe046c14588628ac30ab42b0494381823aca4a0c197106921fe497892d0fbd061e0c382f705b1121e3d6887e80ef014c03b82d8826f044409b4485890e1214020416b841e05aa49fc2d3047e05aa49ec7db05a601ac252493b84060b6249cc2b9126d1a8e03181c4854f0a9c35142af8ace102a152c0bf03ce0b4a14acc8310220a5411940098b460abc00442a3854a0a8a49bc8af0d66170248fcb8d170d09fe13f86ee91530ab425247db8382247a14fc09b014207b2146c1970fb60d42144c8a9053d043e146828905b1041e083810f061124d63b387b88c97085c32543498692183c465493384061c420c5c203031607a2498c1130305101e21b840681ab035406e831480ef029403b492983fe0c22493c9610f39248e07080528a1f24bc496831486d3143c1b443498b8e232c1a48884924312043aa4141837e085c0c8888e803f31b40a0801e923709dc48d432b98da07040df82d30ace0caa1f8c43907e1247e0df82d2923b182c5cc88491335246e0be80409233252c5c88af7170d245e78f83e6922b256447046078c0e1cdc37a490f856a243a488cfeb0c2114f6431853d071d16f61c785bd0a7a218a487c5c71195243636582fb0ff923de63a8fc906f2235a2c5c43111ed108e001828a87bb162c211424d849a0f72485ca6f1a7629b23b9c2130ee5241e31287f48c33053430c4421a06a10822c4c58908892416072842a91bf1ebc7ea465591be1ff2227cc33089e12d22f7c567085506ee0dd8654826f04dc4cc44139f9231d47de85ef1fa23ecc1bc88be87d70fac20945bf8b7e0b7a481c66719ee12d2480c321085509ee13d823491ff058c26148fd9fd6221a47dd0190bb523e61cc88f7882e21f225ac3990969220e7d985ee90ef409c81c45ef899222fc444851d1f921752226c4570afa1dc21c7ceeb0b86218c43b849a843f087c226438b90220e3c1c54071817601c2226cc71055a11321fec5ef07f90d4e1a983fc8be717bc2f943f786a617ca126c24d07ed0fae12683ea8c23220c30848f59106404a443c88320210ec61d8888681cf039c44343e79e720f9a442ced1110923ce3ca8c72918b1e54639485186222142426c20f118908765da821c851f1af414746cf909a31e235fc11f0d7d05be10a816e854722f4151417588ce05d232dc9570cb5116622c86ce8c43253431043af83020eba1cac0330729029e04380a690970e6442548f190922dfa3adcc711049050e63681430eb51f761cc841b0ced15162a290a08bf3159c47887dc8ac715f42b142d785e60b5a0b2c72d02ca17e2195c0bd0265012e195804a83c3028c0f045c5916642a21ced0dd073906de0db81b505a5126e2e2849a809706dc02548b39166427a2e7cf1f0b9d238e1cc88e291e302f40f3439da04e0e721c5c38b00a50e7681c879f084a0e7412d903511df4064810476383ca22f465b87630de5186663681510c3123b61cc835c91d715f4474c6290ac511e623c88e683cb07942c080828ae331d421682d905e60daa128cc6d049215c4128469b8afa1a6a472c62910f5091612285c88f930e643e4419d92aa2b5c0ce48899fd22222471c4170815055672281551c85056624a8cb9091d055e0ab815891c3093c2aa48df86021b2a2e9c5d309350eb684f90a10a22137426d83ac91bb11141aa48db96aa248c5a64175836a05d246cc2ad02651e261ff90968ba7154c2e9475796ce1d5a39dc8890f121cea46bcfd1117d234e4ac879491a30c0416c43d198e20a9c1e848cd9e6e0f9a42fc17f10bd1dd602b877491973b3c44248c582e6064a45fcfe711110f4e78f83d287170e2c40848bb842e086416948b9a01a408245bc2190d250f4e7e88f3307a63eea3dec94b0f7922ce44f90a0916308c465b8232915b091477a455f815e157a2a9c2450b95086e2a9821a91573ef47e848a58b96218a36ecfe71112) (ReplayFast.packedGroup 6 0x158421c896f0fc6065c0bd843b0af200b44c780bb0ace04d406680d100fe21c41dd83df0cc9035622e86648127028c1db4007943a31cc0598127000e08844c38c710186287c50e8c73142e288463790b1037214b44ac86030d860584019812903ea07340e781f703f618842fd811d173222941998c77103a024c199822d18ed024e4578937042a0d9c38c871f0e42024c1488ac9015e00143f480d50be1049e8588221130e31c406188a518de06e4639852d142e0ccc63b8a21060208dc4ac86030d8605843108033025207ec0fb81cf039a2074116881d115e24dc04980af024d08de50e8c73016508b620d87ef015604342c3858d1906085421982910fd22162061cc73018607ae5cc860b05fd061e08886030165059e16a88490fc21962061cb99143a31cc63790b10442285c199898718e231dc51084a9115e182c0c081790f76030c4bf8c6d103a061c10a80b30fea02ac019816721620ccc20d810d030231bc29685b309f6120c103820d03d610cc1168c8283d700b442e80fb0dd1059e39c80fb1075030e0038b99143e2874639860b115e1eec4c390b1044235340f585b90b6613ec4178c7118de22bc0bc8b99216214b41998a2105aa212439687f517d22f942e0803302ce2e1c39582250906129414682ab058e273c103820d04561c841b387190e3e2b2455e867b0616320c219843b10b2035449780c3168d07ae0038fb31e56261c74f832d01ce386415a83491df21c6c4668717001617ac2f98b99143e2874639860b115e1eec6388c6f02f212a450b90b104420ccc7598f01208240145108851003617044498be917da2f9405986e3109208945c390db0e561fd445082ab058e00cc4e781671f76104c7e4856f03d63f5c7e8890d110e17d445f8303201a185c81390390f3e109411587f5139e3f241638e191f66401437e872106ce024c38c871f1c5a2b2405785690cd240642ea90210bb240d42ed825b0c6a0ffc84290990c66131c0cd8b3f0eaa1522116c8110b0e0c6a115c35908f20e52113c15d0115088e40587ba80df110c56e806f10b9056617381588443087463a41878c4202ca0bdd0b1032e065425c8b7506bd05e615c82ad0dca31b2097c27702f5049e0bf858f0fd621ba092c279045904862dd859f0ee50466817807b0cf904362dc8437081902760ae8151176e205a045cc6d04920b7c34283e8800f2874510800718da022c04e8c7705d2105c639858f076a02bc4578c7301261b9204ec5750035024e35887f50e0e1a1a045cc7705d2105c3204007942e42c41948a2118ee105c43e8c7309ea022c40e8a1721620ca45108c77082e21f463984fb09da139427a898718e2353457f82e90b1e1ec41da8081000e22f4113822b0446043424b8c6f024e0a7c07e82ad0efa1e5c16c86d10b821d74097835e800f001c10a408b98ee42c4399818102fe12a2030c8af0c161ee2003ca1f143a285c8588329144231dc20b887d130e35340c390b118e613b42d985b9065231dc63883ed01da001c1c5817904ee09e463a81c500c200cc17887f505a9001e1f690b118e613ec27684f50b6616e41948c71000e0fb485884fb09da13d463880a9194608d4049808b15fe42c40cb835f04861b42045c08b055a090c637408b8152328c11a809304e604841218350800f078c11b8181105e001c0e5879c800f31d4110800718ea03b48588329032e022c2b382f3131224bc5db8834800f001c15481250139001e63a8c7104e6046409080bb038a1bbc003842c844331d4858832918e231bc36882ad0dee15e403686ef125e0d44241819706822db441a41878efa10e463a817995fe2ed43b0409d8dde0712003c09d000d024e07690b1065231d40498179062231cc15c88af0b8105e6139817902421f4c2828363030e159a0bccc75062231cc139812106a207141b18bb7085a24bc2d28179115e08843e285c0812731d40458093085a0182368cc7118de0ab44548121089104be63882ad032e0a340908272824f31c463782ad216210e409386d118ea22041a8410d942e42c41948a2118ee105c43e8c73130e31c46a6810d143a00cc3fa80b2821b04bc85884fb09da13d42d985b907da090c858832918ea0d8c0e2892f085a04343e9846d0acd043657f8c77082e1d7c5db8b59106a065c3a985470612159c05c82dd0dde04343d8412f8efa10e41218c74824f10e4097812718ea112444082728da331c463782ad1152049c224461f98ee0ba4320436785aa21241b386010da2092437a457998ea0ccc4c842fb80c6120a06ac03318da092416f85790d0e0bec15c80af0c3e120c04a801d0eea03541dd4993904e31ca4c8c52d0fbd263e636843900da01e2186c5b306190e362c7838c931b02a4118422d815208b24c5cd07133d0d060fb820706810d5e63b858707960d5a4aec1f912b91fd64ac87f493130b74198498798e6209a4c2cc770b020e641da43d198e2084c1e849838426204411a42af88720aba01cc1ef00720d424b2c96516fd260666281e88f2f0c4435e840a811b02a404083b9019a021c3cb8567011a08b24bfc41b10b525f657f887490a7214c638463b8c7631e24bcc92f137a0d8a4bbc0a911611bee37d86f5015e2b241da46ff855a31cc37f497597222df209eca6f027a29b23aaca85151a32122dec9090ea916262de858910c5))))) (q (q (q (ReplayFast.packedGroup 6 0x1b563e98c6e846f08dc63c449f893e31c225bcbb70da9064e107819281a72bdc0694413896e31d20f0c457082504c607681e0823f047c0984653841e194a1b0c94d120d04b6096836086db254450a836c8dd72524375478f8bd61e3c1a9480d82c6178a405caff07511d866388f01047a1d82401c3b11dd6002c77b85ea8fd731dc1cc84288b87164c2be82f2807700ec16c449b8b86126a3d4c1ad03d61dd416f41e18736078204ccc6d08721f8a009c01301311206240821d18e9120635c84810b762e6406280b28b1b31dc32182e70f5216341ed83bc8fd30d3429d8c6f03d2331436a45958642238a240c481051e31da240c6b70d72120419b83330d291106109891a861f0c8c3ed83ca835716540d542b7856e1104187453d90921a5224dc53d09351f8e636806d11b11f863d985cc8b4f0cdc4a5897f18e910fe5c6854a881316c420c8408879f2b2454e8408843710fc10d413f879e0eca098c13f0aea04c2203c3330b72101a281c3110b8106860d085028b2b16542d346f998f21be20d6c60b03591cee3528c6e8ce323dc39d88be874b215c1d2463d909219c230fc0ab107500ee01d80550a4515b663780df037207b21aeca2118f10036009800d08620d72234c5810b7611a42b645d5917e222443685d4885331dc214861e834f31dc05181a686770cec49f863c8b1b0f1c1e080de861b163414c841906191f4e03685d08f3731cc35e879a8fa331cc41747cd97522e2c5c3427d90f209f463847c593020d423dbc47508e6159a3d5cfc918ea12ec306889b0e2d035e29d8bb7176a0d34094836318de071406b864286fb0df41bd47a98fbe035c0e242f998ea10e417c479d98ea15e4199843900da035c134479398de3ac42ad82c08f1f1a74466420197222424100476592a60db224ec49d0f751cbe56486768da306e43b2464b8e5e172a0f8c1f118dd17fe45388b5190917de5db8b868b5724ac2d54221844204622fac5ff0e25130e368902c88e311c4325437f88360dfa25dc5f50bee21b47ea43d787ae31b2161c2b5098508161cc820482ab053c0aa88d108890b0675d88ca85430b0c15082c11909025e4b580968897163c48d42058d2625fa06ec871089603741d941d183a2081425d47859612155a3becb471aaa2d123bac60b0f5106164aa8b9903091ab619186ac8ec33c34791475d9732253a3acc1550ed51766142893a894b31d47e3851d11ad0616559860b111a06143c9434b86660d2a235c8390bb100d6235803509491d4e45a872a803b0074241462b884e18aa255cb0f0a7612ac5a6425997262e0a12bc53b0a5a2e0a0f8c18903ea07c20d9c92504b2095c0d942f998ea0be43a4459582d216523a8c78516ae2bdc5a3474f8c161eda28dc58d0a351ce63e88b9303e2200c3df4653831e194a1cfc2d502260e7a390c91305bd1c6e21682f706290d2e19b834a861f14e41874591971e22d455b8c030b211bb663c882e8dd331e441846e792aa2e444b246e3919e1862336c66d18d9161661c88d51766161236ac53b0f99127e13b849e8da31d5481746c9976e1e0a363c17d10411b0e30580b48d632edc5bd405f98da017c43445f1973217c2356c5070dad160e0a786a711461aaa1e5c5070a5a13fa050cc770b060f2c1d9409b8142026c0f842fb98de07e417d469998e2209a347c60b0f710b6e16d82d68d172124369467d98f22c2414f45bf8afa1d620c9c17703250d861b085be8cd300a40158c75064610b417b8527101918fe0c0817f0f71131622b84c5092518ce1cc863e8c4b1d3c63a45f192aa25920f8cc6f03de32740f843918d1e30f41c845d98d4e1a2c35545cd8ade000c08c439f873e0db20d7c2e1035d0c6617383190765096e12d88fb206d16962d28c72896f189425b45bd8b760ccc2a445a58d92285c55986ec8b0f085440e84b48ad3115c0acc2d9035205622b1cbb518e915863a185448a930e6448240fd81c203f424544c798de14a437344b99316268a25ac2970d59123e00c82d288f3163c4c64461907a335c247444d8ac631e21e2c23d0d3231c21d5c0bf07550ec61d88ec501ce0cb474f8cc91d8d03c618880f0830f061c639408d811a31da018c2eb076600c41e2434592960d1221dc93d18dd104e10986c6824311a409043e98fb620fa08dc11b18e90f664758c78826304c449043bb915e31ca037cad300dd026610c8098872b25bc637436d95f616f2153c2a718e10da62098c6e86cf24dc639414188e205021afc32306d10d2625a8c788683240c63c42f397f231e215dc33712f105ae230816a85571e3c6394047866a011a154c44d18f1046608c902c853f1eac63c428d8b760ca447c4025804a008435542738056009c35540d3976a1d82048c593181621cc3a84075976a246201bc0d3006e024202ec05d00ea22c2136c64f05be24943af424382fe090a038c26d0a0a31c403882ba848714641ec423795f21eaa116c82718f10886180856e83ef14ec5c1417b98ea0dac64e836c82e706040b987b882c331dc17481a6824f31e445d8666823b31cc457860b173220bc059872d0fea17342e040cd98e602ca003c007176e31cc50e80cd12b202ca066cbe90da9030e16980330fa502ee85290db106501fe199897e800f2c248588c6f018606e4110852d0666261c6388d4d1442001c63682ad00da) (ReplayFast.packedGroup 6 0x167415b45618ac21d1436d4839924e31d20c2c6bd03090d1e1a38862894b3eec252483384d600d2416c0a902c12086035819e84ff09fc21644c98d4e20e4264441d883a16c420647af9602010a185c7af061620823a6ce450e9a390a400caf7075119c67e38c7511be2002247c693091d177e7de8fd10ce1147628e85de90573c5c13e8f14903700ac01483b6903305240a687fc82bf05740af87fc9027008401183b69003147447e461d98f22072264c82b0d55099e7d9888309922082130c79f21ba187202dc05b18d9040e130826702051fce0b5833a8fab091435f41698faa34dc0b447a195661cba2eac5d5201905a60b487a08fab05a43f941fd80661f540fe81288f17207463c46cb9e021b2c63846e192821c422c5c97105b1035619985bb01a915064098c770a82207463c86e118e10b16162888a8a83206440d8849173225921adcc6d0ace026416942858d721adc142409f98ee15ec28c82e9082e1d0c3fc8321013e10b42a0805106b5005e80288fc802b005c00a870d0b15192645f88208a4b1af429243d598ea0ccc1ea459b98da14ec3e98933038a062401d45638652158a2cac4390b290c9e1938648887b1e2c2b743718b3610f41b847f985d215ec04045ef882e0c842f747d991be1b321e6d02d079a40ba3e2c6a708890c567dd83148b0722b42c185c688ff11fc2d046cb915a1b2a3ddc8ad04891e2e40084c28e970c041db427b866609ea18ac81706291d0e63b82e90af60ef2381cc7705d215ec1da4563866e0c842b18b7a87af251c1eb4525942e149215ac80d1d6231bc7168e190dfa14c415a46eb8732105c480403b80f200ea2e9cc711e0208f42e946e18b76225a36dc7430a221d2c2a246cd91fa1b8441946cb9e121afe11e88448d333bac43c464785d20d6a320c6711105129e41e84a68c7302ac36d41f983f2018c044462798ea0ccc312440398f2100c32388b708990dee019837a809b06e402643cb88ba0f2a2e8c64118ed157e10e8c748a4b2acc375451f9f7a132225cc50910f5016e464805a89232264547865486df14d4036843906dd0bd6169843105e90f5e484863887a731c44488852825b31b4313812d07ad0ede365878a870f2444185861086cb09e44bb434788d6154a18ac8fd10660c2e4368fd085f70c54670836485f331b421c814285d7147c16540c798da03bc06342b58ab622b2152cba30d1d0a7e63a8017002a1a4c17c427b866e1a5212cc2b5119622143fc82c2823f0f4c45f41038f8a31ba056c5bb04b102362cb859d0ddd015e510829e80631824111402d98ee12442c787ef18e60874443805705720bec63a8c6f09ca13d427d84ed173233942d985b904f60c2c01688af18e500b604682b918e608746378c771192006c6388831109200c468f82b9043a31dc61980af015202ac016868700661fd438187090a4a059a018c2a519d20e5c1cd83a1042a31bc63a82ed00d602cc4998095038a047c0de8083020602b401842a598e6085410e8c7518de0edc152823100d624cc02942a598e6085410e8c6f076e19141188279005a09dc01982a4811b31b444085790dee01b431283f507be0d5c040808d003620c41758347015a21241c3449198e620721eacc6d087222021c3c38709710ede0c081cd095106c60d8811e86170ae4639821d18ea31bc63b85d10daa07bc019806b18da1a640c4818f08620a9663b8c73003620c442481670002047c50e892b0d7e06f416982eb0922028c36683b684f71fbc639821d110e015c15c8c7518de31dc61984fb09da16cc2dc844307da10e42198c6d11aa23244618c71061600cc03588af003609ec10a883103de059c0c78001054a1f62185cc73043a31d463785d1115e09ee6398b991612006c10a883110921f3413d860b0d1e1eec0c08207041a320c408882d061608c433d855e84f7073c0e6827b01bd0bee6378c7518e613ec2768b9900c60bec2e8820b12ad015e3f78c73043a31d44438c6f09f613b4672882f1062209c4248c711112223444988a100c604a402b81c507ca0f541da48a18fde339427d8c73043a221c4138c71112622346378c73104e31c440e8215114208743ce836718d92286029896104620604254489398ea31bc63b80a906ce31b421c82ad0c4922362c78c76911331cc41782eb023e22bc639872d0b81221e63986d312a62564059488198da31d4637898f0c4921e612288450fd221c611e885c8c83106c320486f98da38b437e853090d3154c30785ca8407080c0f447ef96122e645be8959018a31cc05944058a7614b45c143858b1e1fba1bdc06d007d0ce619c838500a50ce61bd840484a731d419c825305a511a62cf821308d12186161855290bb3bfc2a9452199062044290454190c2027c2a0485998e23c0411e8f09122d20fe5928b2d0b69058e0b188cb110a1fe447f480d901a1e4a41ace9f0ab6243a39dc5c7115a156c39d8e9e8f1f17a43c743e3901a0f8a419cfed110d20867f688f48c233fb430847af9fd623d225dc7af0975205e3d78fd68e2f1c5c25d43e79e420f9a3f4cf2111410ec61d88ef681cf039c77b46f181ce3be2005c0e70015172637885c88b971bc42e545c78de23bd215ac2b50b8d178e15a85e282c7058c2e343cb86460f2a18cc31918ed04f6485813c8fa72edc3f445a792aa169a368c6d118dd)) (q (ReplayFast.packedGroup 6 0x31c463a809f057e2c242548b9903020cac34a80c512b202ca195cc6d08720ab403684f909d20cac1c68c76857f31cc04f8c6d09e231c415684a90302007663a8c6d087201b463b858f003a085415f401d98ea10e40368b091732095c13d8933038a007463a84390926189a00ec785003a0d4207ec0fd05ce0ef215fc2bf0efe04d20cdcc77010202a4170819b11760af204acc75012a10b40e244f198e6209a270cc7705d2105c121888108bd0d86073800a813f31bc30985c518f213842b985c518e6027c1b082a918e220944118849088913865878cf90aad11165cc896486c3171463c85bb0c25027e7958685047a3bac70c883d0c2631cc2e28c7918de1a2c2be82130aca155c5858b0d0e5a33b480c84e109e23c048588e2f0bc6039c34e88cd0f1e0d1463b9005013e3ecc38b830306c21a2c2f84361a0820d847e485c51c32178c77580e7107a1a7479588cd1de63c2422288450c6d13c6109824b0f22217a270cc6f18e6155c5858b0d0e5a42c42e28e190bc63bac073883d0d3a3cac466878f068a3bcc7588e9f0ab613c427088af05861f547e487ab20820aac2e988df063a1b7c80286368d17171463c85bb0c2518de847907f0ce2221a222ceeb1c3220f47798f09108a0c7422288631f66090c31b46858b8a31e43098c7318de1d6c2dd8bb7122a2e645bf405186ee01422e2c02d0c2516267dd86891fa21e7c45f88b90b110efe71783bf18d9118e83f86711f761a247e8879f0ff220dc84186310e621f64810824d201a1c3445f844710261712127c24f0aad0eb648683ad1131108e20b888088234084231887711190eb6431842307590b2e83f879f106e0e0c42382cb02b61fda207c411081d0d3e342834e838712a436981c310622122309c61318ee1a2c1f082148d2310e42b384fc8d1731bc249c01b0b921a2a0a9c4c50926054c0d443bf89363bac70c8899077e057c18087b311b911167dd8fc91fa211122ffcacb15aa1af422885ff11821702231d08f205a01ec34884628c27184c63b8c6f042a199c5878556877f3bac44c881b10260edc14583be8d9b23f4366881b10260a2c42246379d6218dc637464b9c322182323ce190c95014602886468c9731b471688b48b13185c39883830b1104765cc80c5023911167758e19117e046c0af864b088a053c3a543bf829e0efa309c61318dd21be70c886e8c9b163c32643ad9dd60eb4288802511591b7e488838706f21b7a24dceeb1c320b0c2a9849a90c331b471686fd0c950f9e48b887107cd18de74f855b10c11296252900c8b13420c31b447984f211e224dc58902a2126a1c5c38b089102ee85480ba916b1bf41df48ad8aa60f1443148a98ba6226231bc7ff07ff0ffc31b48a797262e0a28ecfc70a3a31d21a2c345042a31dc63a8c6f06c30f84278434598de31d4639836110620d122b0c6350c5d15162a28561157a1bd2451c32911d907861cc81e0910331dc1cd81a68fc317ac8028881108e403434488bf102608823acc82b0fc1126e77588630eb2126a3d1d0a90f45220680c85eb2042186c423483d8bc61e4a3d1d09301771da405d427f8dde09fc49445df88b614d432b86930f4512962ef84a4859718c441e85dd213e42841f584dd110210520eec1dd059507fe216818903fe07a23ccc4150499081e7628ec70f321aac10383c0914331d4636829f06b522363cf88370c2e1cc41c190830c62424c855888c908721dc2f2879f108522264448258912742c42234281850209fa1c8ca15072115ee2bd88e8910709cc1db44e197322554270484390861fe22f6c7d90e62224a1e3c7ad0bd90f061e083c7190512467d98883201a408430d879f084a18b43ec83eb0e1a111c85487890e6225cc817807b0922176a449c78911251fe683f87f885f331b407282f8910f403436cc6d9213e428426e85eb0706408430d879f106e18c436c87d9214209345b3870d1103173444046378bba18da3fcc7f90d5e111c38688870499222630782c088c741fc810861b0f3e222441b90830c621cc43ec902f07d62a3c38687f708c5225e386824c911b1f6444646d98bd640841c1861b0db10f8e0b1860f07c51b66316879f0db1098630a868907060982449d0a9111b22341f5483d8c6220f2448c19503d12236223870c90db15bc288868910d9222e20a83ea911341fc3fc86af088e1c341f5888783a622163188769099a423a440c731088e420c357487ba1061fe2436c62d0f3e177441b8637849a42a431b484787061e7c3168837107b177485483eb0c6f111c20a462f8c6e429a1ffc3ff0c5d1ffe1ff90988ed31da431747f98ed2426230dd027207517ae812861a8017002c2f545e98bd217aa2eed0db0bb9178686d85e0882b436c20a47d9a1ba17723a2d0dd0bc11c3686e8414825b04b463745ab8b560b5202bc05718f118e63fc8c768b07058c2c143718b6e0dc21bec63918ed0ce61be83388d5b211c63945c9906231ca1b7c32106dd171e22a86ac864f0e5c19342b5856a31b2286c5c70b910c36286830c8327116c0c946718fb219c22e3c2590b8d0bd638682f48bcf2ed42f3402fa05a40bc2b78a8d005d0f8e1f188ca8cc32edc5c1459b976a31b4156843900da166a323c5190c8d10f62b787ff087912967d984a48c131824330421f98e2065410f46db865e0cd41ad42b78b6e) (q (ReplayFast.packedGroup 6 0x1fe431890830fb21cc412685e50e1a111c0b090a8835f09d44b440bb8dda20c405d4161a13e428426d84dd16ce0eb208fc02d004f009c10a40cf815e1a6a013cfb31c32178c775836101ce027c6398c75004e31e400e80cf01aa31dc4148b0f0aae3acc444869d0be63bcc2338465200a42c435286b31f9217c413d90410d2221bc08387ab06063cac09988790ba60c7413b40cf9f6638642f18eeb06c2039c74f82590d3a17cc63a801d004e31cc457818520822e6430584a90b0a1acc63c86fd1f9231dc80283e1105242c44b28b0f08ca119c19b895912a610fc3488e2d0a1a3cac466880f067e14fc3d5884f158e230c34383030986406439a908f1f9231d483f86cd0db2098480687f70a221c3c40c811e804f31dc1068c731612033c0bf82bf08f2074c00e8c77200a027c0bf819d0b1e31d4199816b035e1a4470c85e31dd60d847d98f2b07ee039c04f801d0dfa38b41f1869d119a1eac1818fc9109e3bcc0dc8c750d4a067482080c1104e24e475988a503e23c044378119076e21a478485d311fa046c44c900d0bca21dc2109019004d033e63b820d18e62c242548b99104e0604638847905b6007463b882718e222bc3ae86b303863acc5848c7504f6182c0f58e9f0b0a067404f816b1e56006c1b385c908de21240b08c750af21a4406782ca82c3086c5638545013e3c0470c82c3003a1bf47758e2d10d240648028fb30bc60d8407387610be6096477988590f560c0c7e4884f1e1231c411e819d2082423c83f81d902c2001c817856f0cfa181c404880505410b6e34a80c512b202ca15fcc71104d086e45786b30c0e1ea205dcad7142e0f72013d07f211e20dc2f585db070602ec4b98023004e420c45987a2841b31d404f8c731612083406a81d2841b31dc639820d047a40641cc90051d3e070c5cc8eb301063864161801d104e3c045848c7504f62e64457860b033a41042c286b31f661bf4847809f20fe3bac00d83670b9211bc5f388490e561f342a284c3059638b44348f2b02c1074e5cc8695018a256405941619c32178c775836101ce1d842f982591de621643d583031f92213c7808f09058631d442286cd1f7617ac7e883830c5a1a243cf883721520afc80690210e62420c84990a509a6074c126821b0c6a176c4318160859710e438583a4857f3bac45f864110361aac2e942af917e190440d815f08d60e3a141cfb31f9231d47758635205a40bc03d83c9151e1aac32a8759064908d65cc8695018a2272106cc71104d07e6806841083cb0a6428b84190aed020e01480270042163c23c808303021dda0ecd0052032423c7e48c7520fe1b3442285eb1f7607647e8900d117e204c40c88b30fc1046e7e487e90d52046a0ecd019211e408430d82ca82c32264441864682af0edc09c828312d104ce45782aa807731e407680ef11760f6200ec01d18f231b401d82e50b76055c172801d18f216ec63988af06220f7c01d8ced02c202bc5cc860b026625920abcc7518f231dc2f88594826725ec37940cba0fe38642f18eeb06c20fdc0738e2f02c61a7446687ab060631d47798eff1e123f2442786cd0c2e0e0c6388c6d0586126c1df8879063a403c421403b807605fc195801d18f20b942dd8ced0b6e16c46398c7518da10e42be809f00da182c5cc8965066e032c15682130266027c63c817504262e644b283370c1622bc2be831101da03bc2b3862905b615942cb8c77042605fc2be809f05c2239437d851303b2075c0ab81e501fe260a099c40b0266166c56489150aaa1adc184830481ff0e040fc40cb8b762e644b2895312b231c43ca403b8656007463c82e50b7633b46398c7518da10e404f806d095222bc3058b990eba259419b895912a60dac15680cb001e004407782af1592203c35b872d11c21dec29d81c5126600ec0c4838c8197007463c836b0426027c63682ad1c32178c775836105ca3cac7d983f701ce38bc74f81630d3a23343d585bb18e62e644b2895312b20cdc77988af0eba12a40c0860b0656410467685b70b6231d421c857d00da3f24065823d18f216ec5cc896512a6256430588af21623cac18882ab0a7e3c043798f09203240144b6884506060afa065c40b0a461f8c0998ac901fe18a42b2859704c6091c40f82350d6e1cb406588e10ef6320c29d820d03d10e364b181e886d7007463c82e50b7631cc5cc896512a6256463887948657007463c82e50b7617c2184c247103d0b9600e82e518da31e463a832b01da03bc1848c7686571bac63b42e598ea0b9419b833304f6355433742e598ea31b400e8c79013e0cac06a85f105c90cae6398c7518da10e4195801d18da03b4077830918ed0cae63b88af030a13f2184cc79073208542bd42e598f231dc1cc843909fa03b407783d90429041e7758106857f3f7c7dd88d70c6d09de80290190c6d07d663c845d079605ac63b81c10fc9041e12283e6809f14640bf8c7508720c8463882ad00da036c0fa82770312013c3638309020e25a43e98299113e2d34497887f06d614e437740db85b20b9463a842d05b2036c0bd40bba11e41fc41b863112e6420c84986af0176178484f90a1049a2d9c20a85cd0ac2134a00ec09f18e60afc00e81b90655007615f84f118e2007207ec0fd18ed0cae5848b990d2a03144ac80b2803b027c0bf8c6d055a007215fcc7309e2) (ReplayFast.packedGroup 6 0xd9c63882b9112101f663a806318da10e42b3895f00aa139c36d8c71104d01e61788191037e06d4062811d0e5a219c0f4403180c614d40188079104e030439e407998da159c2478099024900c60c98124805331dc00e809f00620ba40148c7908ae105c4c2888101520212014c01d18ee00c417480290b1e027c6398417110201e405483b3010e01f44138939042a112203ccc7506420ba42c785350352209c6388939032a0854042865700d601e40be82fd0916168c2cc84ad0a2a09fc17d408598ea0c84174858f0a6a118439182d900f205dc03582f480f331d438d82d8806300740148c7300621acc45782a918e2232419f403198e631dc2c780310152021403c827912c10216018802918e61acc63b8133173231c410a808280f331c40584031a00a38642f18eeb06c23ecc79583f701ce027c01480270d3a23343d583031de631dc2c7801d20fe00c434b90b1010a08f409783b70ad2264c7808f09108a40147e48fb3099a067408c9041203201e2042cc71132500c600e81a9005231cc3598c770b1e22bc00d813309522e643ae8c710302172401888490e4e11544b240798ce21622018c02b12c60632014cc770b1e31d404f8c6d00da00a463c803105d231cc20b843900f202a41d9808500fa04d4156882718e101e604f801d18ee00c463a8c6d064214d43ef836f0b1e0b642598460806300a463c809f18da1bfc63a8c6d087231cc0148c79013e01b463b858f003a036c0188079023e049c0a082d8823f31d4636806d087201e429a84a9023a22bc0c0875d023e2c3c13d89330e920b642588202828304bc092412798ee163c63a853500560bdc173815905f6177c07b839b012500c6636829f18ea01b429a831101da159c178819108b6049c08e88af173204cc0f4875d018a140c2e488f1016600c440382c704561fd2093c1b7109a049206dcc7518da10e414f806d0b1e115419980db0666115402886970cca10044c740db81b603b407783a10249036e03c80db09f904964c98c7081b71394253402998e6036c014801d055231c409986b710462124222411f98da01b429a898f03161c9a07ecb9911e61f5c4a9852a81b731dc0148c73003a00b40f0823518e21ca4099402998ee00746368029013d02560a08c7518e6115c14f80d508720e642b385bb00a2100a014cc7518e6050422b85bb00521ad404a831f061e04cc10f409581aa01464578184809f115c63a829f08720e6409380ef080500a663a829f07320ccc1f840279c32178c4a18888803b027c63a8027012a047c0b08c7118ee0c8420b805102fe036c04a8215038e31d404a8c77004e0c8420b8051013e007408f8c730d660584638817f0a32163c174848b05320a4c0148053203222f463c819d2082401470c85e31dd6039c3b083611e5623341fe87ab060608f4780824318662c2437e908f1f9241fc23c804f04620b64321889f1c5a02bc18083e30d0e3bcc39a873704923c241108925108a1854255875f0ce20e0c094886d00d6138485840db83e231dc2c7817f024a31d4190841700a21464174848b0056133c07e80db086610dc1f28215062e06ba0f8c21510c906be0d78520805331d4190802b0052133c26a80db086610dc641416198e6209c63c409b88d6174a04ac11f18f231cc00d8b09106214f40b0811f18f2027c00e8c7312720854060801b004e31dc1748417110231d41908c750a5a141c619858f05d231c45cc81eb0952020c0c083af0e66122c3bc84f908be026c1f782ed00d610b42d08575012a143c3be84430d1a1d5a04bc0b30e32025a0eccba9123d070e7758e9f04b23bcc28683f90385058608f8c79104e31ca067c6070cd622f4067411f803a009c08f8c7718e615f40bf831305d219fc63b8695082e26144bd80af0d85047e08f8e190bc63bac0738e9f04b21a7463a802706f200747e4809f18ee401417481610be216ec08f4161a08216ec2d885b719da105c6398f2b0ae642c431c87b10d6622bc3c788cd1d660aac103860d05861b2c2e98303063a40643f78636823f31cc00e86b318ea009c457821503e20c8482081d91c32178c77580e71d3e096434e8ef306f21bf47e48c77200a23e420b839907c23cac15590191c5a215431c90b10f1e23346388f010a1a047c306823d0b9619c41818863063a05820f8cc73003a027c63a8027042a07640f88c7103ea17c20f8cc7705d208541c8879505da0e641ec8417034d0766013857d18e612a40c08b99161231dc1898695018a22720e1c8450e1e047a0b0d07f0bd60e0c84781f8823f3bac43c8845078a1322013ce190bc63bac1b08fb3023e31e40138f2b07ee00742dd90b118ee070c109823d200a3f2463a809f01ce40640b0817f08f2076400e8c730d6604ca0eccf010ec223343d5884f060615cc75988891de63c2442286cd0bd607642f8904083b33eec7e8908f20fe18dc45f838310262064110846282c3047c63c802718e600742c28e190bc63bac1b08fb31e560fdc35985bb2162070c109823d200a31dc7e48c7501ce3a7c254860b0be22e640998573115e0964820875d0106259478087611d663bcc4ac89531e122334161853f101e21143d5884f0d0e2b1c36f86710e6a1cdc21e84c91dd6154c08d900d02c1070e6388c73003a1acc0994161a11e3f2463a907f0c2e0e0c43b879f106e)))) (q (q (ReplayFast.packedGroup 6 0x1a941a58bb71d6621bc083871706661ef47e4884f0d321b7c8478045203242c437390410dfa3bfc042857b0cce11f43599005034e016456480ce80b70444820800318e601943de8fc921620124087803b18da00fc3528349187e0e647d98e190bc63bac1b080e700a214bc2f986b30dfa2bdc5c88045211e155c759886f020e1c5c427901900b631cc4ac89530f29016e5c2853b00b6000c63980490076043c636803f02220d241cc858111921acc019806b068613f402f824b00ba0f6202fcfb31c32178c775836101ce012401d80510a5e17cc0018c73021e31b401f86a500ca2bdc2ab8eb310de041c38b87bd1f92213c08888c90d6600cc79586990dbe3eec031866d0e6e1dac0359019048a410485886670732160437e8045211e3bfc042900510c61b3407f847d012615ea02dc1031dfe021402f844300b63cac34c86df200a016202fcfb31f9238642f18eeb01ce14bc4378107109e0d842f98717048a410463688c90d66000c022908f10ae0d8c02f8f2b125e1a6408d87511f761b7c185856f0d1203f4810900d2009016677582451f923ecc34c811b0d9a3eec80685eb2042186c07e80592059044600186e700cb000c01d8c7318da043c02480d5007f0d2461f88c90d662bdc6378bb70f1a00fc12e80330996044202cc4910ade20ac431403b98ee000c63984390732049419b803b06220f3c41187c70e5900ee024811700062bdc639811f0aae01b40878349024a0d2c29d8103065e0cd419b83990b0230f40bf857b00760bbc05680590f4202fc458822f117a182c41187750c7a071c0e7816d03da120c0328197057216ba092c10f0732000c08f86e7087213f407680ef07b1047e02480d5022d047633387b709f9045e21c810f000631cc6378bb7118e1e341bd811198de2edc1a58af70aae1f3c435892f06c613ac3338c76821f31cc413406584fa1a7a012c1b908e611d4186839902620cec2b382ad033e009403280df09321b82056c0ed03cd017e0a6815102d20942028cc6d0dfa38b470c8ef307c60ad2024c00300be014463984a903d61d9c2dd8c770b020124088813318e2115c3b8404980061d9c2dd88af1746182c57b85570bce25942a580ad008631d44ac884917661cb441281a3034a14fc19f880f0d0e08e45638abd0cf601240878239176614ec1a684390e160aec1ac82c511ce11fc3be410f98da0924384810e82231ebc396410f858a24945438a74813722bc5598ba30c1624d4498405180be01441a08c7680a3017c305800318e60144254876718ee0e64333810f0d660c443968c6d1212080404d854d18ea13dc3de410f80be31cc63b83990b0204447958117021e000c639805118ee0e6408881170f7a31d45648af704f621f2087c0030f7a3f247d98e9f1c32215471680311f763f442f18eeb01ce096434e88cd200a0c5463686fd21620d842f9871706062af4563805118ee199c82088af0eba07ac022908f1746182c2c2802f20321a2407e847d20421bec8068735021d045e63b805f07c1044602f8c73000612a43b38c77069230fc457875d03d62e8c30586f50de606b40b8864f05be1ea408b891304aa256442481a10b520664143410f9d3e0abc45f8eb30e7e1ff207fc5eb092103f63cf8617084a18b42f640db95fe22bc5d1860b04f610e442888570b9206b437a8201016621240b28264819731bc5d186f70e26044409b81710e41027e74f8fb306aa226413986a71219017e001805f18e625f4254895312b21724158405f8abe017c2dd83bb00062e8c305833318e61acc63b81110d1e0e64596876706ce17245f6891d10921d9405988570cbe17ec22180838e0e1c640e4405f88ba16ec065809f00062e8c3058c6d18e622bc06d80fd01fe31b4156816b18e622bc22e857d00062e8c305833300da10e463b868f0e26020c1cc86330d6a17e40c0836910ae0b8416b881f05b21bd4123805e81ff31d463b83990c6604843f9887d187e2b2457c84810dea20fc2da81ad0e9e182448981d105bd03f66398c71104d036e0288c728197047404f80031746182c63988af0f721c4c58c8b210f961f5c06585bb0d76078463b40cb932631c204fcc6f023a31bc4c98c71068a03046368439013e31cc63b80031746182c3dc8b19066611742dd8399024218cc1478857187e06cc24e409f915e31ca04dc4d10e5e060a04acc730d6604ca043c443087206aa042ce191c5a21bc434407d9dd622fc320881b02be026a03cc813021e04e2027cc7705d2108a018ce190386053c7758e191d3e096477988790062057426440319dd6386474f82591de6070c3e2887880531cd4264401d8b7611742b54003800600745da83a2803b007463b83e10429009621a840e803b0874001c01d013e31d429a802900c6000c63b864d0a0a31b41b38c7301820ae446488af18e206540f4820b0eb9000e00e803118f231dc1cc8c73055231c404f8c7508b200a429a81330f361acc1888c6d08720dc4204800308e201e40bf84570042163c0518219107602dc0eb81d502a603fc2624003813e007463b803118f231cc1548c71115e04cc3598c6d012a42c43cd804f20821ae47958fb30052009400190051d3e07ac3ae856f01fa3acc0654079836e123a018cc73003a31dc63a8459013e00a403185350c1622bc5cc895d006201e403e88270182) (q (ReplayFast.packedGroup 6 0x285c1cf8c33046e2aa4300865b17fa17fc0198b9d17622d444ce8b4d13f616b2005c07900fa31c40478131066631cc003802518f210e429381bb001602cc17680c30cb5002e000800b0ca1023e6398007004a149463c407d800e0094636819d18f101e60128c7918e6017400386bd1566182c4578ba3093a244c04d883080bb31cc003802518f201742928c7480bb31cc0128c79103a31cc012870100060ccc6378c73000e009463c8c7100ba06e403e8439055a285c292823718ee01e4312407d804a31e46398007017631b203cc59306c90176001833318e6001c35e8025156622bc26c81ad00ba10e4457860b18f22acc29280ca80bb31cc003802518f202ec6364007804a31e4639800700062072028cc0317421d4a01fcb910bed00c663c881c801724bc1294007800e00942498c78800f31cc01280790062001c0478c7918e2002c10e8c74801731bc15681b918f230cc57c83330a5a01b445286d510fe31dc36881cf039a065c5a18bb50f3a1874432400798e6009463c8827004a31e402e8eb310de31bc70c85e311123cac01886a50d961bc463686fd1c5a1cec29788cd1f663eec40b800b07ee1c5c1c38c710372009463c8079211e4104639852d114a401418a803f000e0f5c31080b2800f3f247e88c7118da1acc759886f18f2011480c8f2b18de22bc30e8049105e01f4418817906ce02cc806884902ce0e542fd8059204207f438387190e3e04643cf87c30d0e1cc4212876d00a2001c2eb405d843a31d2018c02518e6027402e8c7518ee00c4638896718e6009463c81eb095200b43b385f9072e036a02ec025043a31e2018ceb31c323a7c1618079008a423c80c85e318de2224378800b1f663cac1fb8c732082009463c8c6d1c5a1bf42c1852f119a1c5c0568c751f9218744278c77200a3bac018805d06063eec01f8fd1055e403402c879f084a18b40498c711e0208f40428863013e176c03282830f12421420f90a909a61784016888a815b0f5c31080b2811f31e4413407980f231bc012808f004a087463c408f98ea0a7c63b8c79011e02c4638409d98f2209a047cc6f055a04c44b3843a80f3023c6368c7300f2009430e8c79104e31dc638893918ea22946378009061a06e41998529098e076c0e781fb039a0a443da82f706722044219817a811f38646378eb31f663cac63686fd10de38b46398079200a31dc7e488af2082009474f861d00623eec7e882af201a023c049cc73004a209c63c408f9f663cac2f188890de21cec29788cd1f92213c02e805900160fdc38b8303007e1e7c2128eeb1d3e31d480c8c711e0208f44348863013e176c0328283210a1ffc63c8c33008a20bc02483ff106221240b386e5000e156438c871f167e29a203ccc6d18e6009463c83d70c4202ca02fc3970661017618a88fd0d32206c0af846a80ab206c03c40518f120ffa024ca1d0ec9009663980250a81010e57b8660804b009463b403792b22df2012c0250b7600dc63a87bd000500de0018af7004a16ec676858100062e4402487bd0cc231bc02e8365006e31b421c82ad00da2df419b8b83080a1f4c2cd89330fbe07140c4818f0ace0b640688055026a098c3f784be806f00942dd87ef1f6600940018b910b7631cc01b866118de1ef402e805f009216dc2d886b316fa014419b840517061b9c820908f1c32178c77583611e560fdc0738c6f1d66222434e88cd0e2e3f24427823d1de63c0478488450dbe3eec7e888bf061600fc37e8003008a16ec85885b10b6e401480680590f3e109431687d9049a1c3422390a90f12019444c8863010a10e40368043038a071c19c885e80cb179412d404398de05d40bf84790a7610e402180d680bf017c4a989591189017e0128003172216ec5be405d804a16ec6398c7100ba254c4ac879480bb000c5c88b7c808731bc036843902fe16c42db8ced0b020f6c19a8693033602b42c6812b090500de01285bb000600dc6388c7312ea010c469405991de186a01bc037055101462c08fdd1fbe206c4098781067225b43b1403fa03217aa01bc03712b2254c066403780062e4401285bb16f9009663b802503c200da01dc8b10772248c1da403798ee31c463980250682209a012c0250006034c63a402598ee00fc7d98e190bc63bac1b080e700761d842f98c71047a3c040018045211e01242c083490b3a165c80c805f0d4a3cac4668717004a31b402886fd1e1221147dd8817070e00dc02480d500bd00de85887bd1f9200dc759886f010a174c08d82670bd61b9c820817f03ca11e40ab8899201e0e748169005092100de57b8b910cc1009601d804918e2017c01f866700060ab4098803708720d242cb859d089e199c2c083330a5a047402c887f0fce009201bc0370dce017201bc34b0d2600dc04784b680bf00ec638803f0732113c0018af718e631bc3f38bb70d9202741a5828f00ba31b446782490c320b7c26583a480bb0e6421c813109fa03bc2bd403f98e6012401f800315ee03540e9405b80861a5444e405980da0ab421c8333037214b418682690f3a21fc19c88b10152035c4a081f2807f31cc0018af7172231bc2fb895312b202ca01dcc7700b60124087833506920e642c0803b049622c405183d880773cac1cc810f00b60cd47d98e190bc63bac1b080e7009200ec028852f0be6000c6398c6d007e) (ReplayFast.packedGroup 6 0x5246368c730902233c1dd85c0829731cc63787d1106221243694149800616ec2af83330a9231da090c12118ed007663c81490f360074638414998f20e6463b4141816631e209cc20f128904d635e8c7281a7034c08e8215096a31da097c17f0709038e57b80e2803303ac00c4129825221fa08cc11918f1034e0038133000601e463c8af91866285c0978c730e021bb406982f318ee31c410a859306ca04d429281390a5a0ca421c879d0dee01b415683770b1504e66368ad707b904d603c8c7918e6149463a40798b7601e2097cc6f0fce000a094c52d0d050386070837c8247285c63c4119942e08da077ceeb01dd043617685a50f4903be36e808d022103b663b84b50951009601282d881c72e4c2fb409198f2024411b40d398f220c2057cc7705c2174200cc33d0382006204bcc7708360df2001c1330005020e14d80e3097101e603c839918ed01e60418c73090201e402d80bb18e211a463b408380f231dc1a0821480f3016c0038c7300f231bc0418123012e0a3463b409780f231bc09987e70005020e099800301062be4639807918de30cc364834504da025c0978c76812f04cc3f380028107025c10a8082812f0e6463b408380b61174226401d8afa007203cc05b000e0ca46398133000631dc20b83990b0204d40948af900f20a34041800700b631dc292828c810731d421c842b00da1bdc07780ed033e25541af86ff115e2e4c3cd862318e2025c4b3835b00020b740598081027217d203cc12918ee0e64003841700b60ca40698c7500f204a40ce8c6c80f310340868389132631dc1cc8007082e04cc636800718ea31c402d852d18e631dc09a85810182020c0dc811906be01e40fd81cf0281020e63988af0b822fb42e4801b088622bc09980030eca059c0f580af0c16020a0a0c1cd1305025e099800318e6164450b858518ee0e64003841700361724356846f090e2ea417487b10eaa150c0de809681a704cc069800282730da4216412998ee0e6402d812918ee001c02d828d02721e6c63841298d9e04a46384139800e016c14681330b020e64001856b08e611d42f78838825302546364079826631dc2c0805b114a04a403c8820826b016c00383110d7a228a099cc730a8104be02d80070d6a0a343e48443025d048e63686b30dc5047e0ad8138810f03943f8884b066e021a08ecc730a810446455812b11361b7206bc8fd01a21b7402c80d6820f31c402d8195095e20ca07ec6050ce500fe424803e816b2ed405a40cb8396156205ac5590b92072a046c81b02be02341a340458c6203f408883eb082a041c852862f008a41fa02dc0cb0006001c02d8af70ac502be16a88490bf902763dd80b480b7027402d80cb0006001c0578c7918ee105c1cc8c73013602ec63a84390f2d02d635f885d0fd102be02d8c73104d02766368c730d66016c46488af067d023640d8813051501c657b86e90dda0f1a02dc0cb00b6000c57b811e80b701c463c80cb00062bdc639805a80e3032c0018af7028231c410980af075231d4003832100da10e45c98c7703ee07141ba83730b2a03bc1cc841d056e027409882ad023a16043148565011a02d463b80cb0b02001c0018af7028202bc04e8c71042604c41d48c750b2a03bc3148565187e0ba4190806d08722e4c63981f7038a24cc156887505760c44457833f00e20e6420b81230e161c9438e849f0df604cc3d38148816b052c0ff409d98e20ab41cc82131726202c63a832100da10e415b809d083a154412b826f026a0712057c0cb000631b463b8399000e105c57b8c7310ea182c4bd80b5015e1c0a0a4c37718e20ab421683d304de065c61f8b4680e331c41568c750426167c1b78070826f1e7c09b410f821e0aa484741418196000c57b855718dd04e60a48226826f1094087413598e210b40c4828104e104ce5358a8f0e85035e1c1879f01ad04765db8af7114d043e08e810e825f31b439a834e8257147c2ea410fa0fe043a06bc8370ed2035a087c87b110a036c087824c824f3f1c25240d781ae03fc3cc410f8e1a03fc08784cd211e1a82081c6490dba034402c8102823f2e4408f40d1a0320342081c3830f3e040a092c79f00ca047208fc95516f904763c4863101b60934386804501fd040e41b8769020603fc44b405f85920b4402f411b98e6209c63c4119884e0a6428d41178bc6222441e4111a1561782087d0ab1125041e85584d2820742a43a240ffa152224a07ed0852125036e85887d881af42c42ee40d5922217aa068c6110bd5033e18185ea819b0d5428e407980f231da018c5bb0061032e2a08c72807f2bdc01f40c38af631e200ec01d18f102ee0998c72810b021432540b1906231e202bc39900ad02b64178c72802b004400a409f80163acc298873b18de0914307850c813b10e43e4409b98e604cc14283a8812731e45fe8c270afd023e3028222800b00144298c33017e128203ec2ad127231b203cc0a3042200ea02fc45115562aa202ec139115100de16e805e804b018c40a400b87c620f2003c215004a31cc0038c791039001e0128c730006001c63c8aff172200dc41780b30aea1d92003cc73004a31e400380031039001e63980250e0231cc003802518f2024c63b8c7300ba001c005807d011e0ccc012843900f1024e2928c7480f331e4418882f02262be402886bd1566))) (q (ReplayFast.packedGroup 6 0x11dc0318675101a04a4639875f029e019402f8c7080e320d433a8f0118e60562032c019000e31b4025805b037602d4450406380323c0463984d6801700640998eeb1c32002c33a8f010165017e3a680031c8a390c3a3864f0f1a017c5db80190e9a000c7228e430e8e193c037847700b6001c3b78b4f0cd224940aa405f8032000c03784770a6d01760998eeb1c323acc08b86751e02006463984d680ab04cc7758e190dfa030404f40478766029c24b4041915e1c4a011c14300a5006600c8010804331c410a838a8027406400940178d8a0072009c0d5002d00460088c751732252c4b24011802225545cc89648023017c63b8c7300b60174055858f002231dc02f805b0426086410b8c71040a0254636401180c600441448eb300ca19e2008c1331dd631dc02f805b083601745cc85d105ce02ac2c783b900c6010405b82bd0d5600445cc805b211e03844b28c710b4e0254636401192ca016c010805d08523ecc02f8f2b00463a7c19680e70bd20fdc160869d119a1c5c023801318ee106c33b85b70b620154820907f200a0cdc4a585a708163f247168433109e23fc1d388fd013a0042032cc7300b625642d38c6d119e0cfc360824e80c704cc639818101da01e202fc05b00ba011c0098c77083600b433b405d98e631dc1cc805f05e2017202fcc7707322e64062839b008e0b4c176814080bb1e1c058853c808f016c021cc77072e02ba009c05b002631cc33182f100ee1e1c29e401380b631cc0728c6d01d603a41888c770b1e02ac20d83990026085431480af07722e64061866307da16c42db83fb115e05dc155833f18e2233c63781330c8a2594225861f00820af44a582d901f203d419c80630112077c0e240218042054a01dcc7506ee1a8a010c0211726010a010c0210176016c63b803b08360e640108c7300b6025435c809b0d6e31b463a85d9066e216a01dc79b004331dc0118c6f026631c401088011f9231d411e815f0ec23c042c08eeb02c23acc74f805b200a3cac46683530f560e640098af710ea09ec4aa90410fba25fc2d885b7203238b40b188ff0cea211433880cf02223ecc35480ef00b240843cf8425007604cc02d801318e23bac8028c770b3e06541e8810f0e62019403d83cd0d56017201dd08f026e0494398807b08821aac1db88a88043016c63b8399004200ec0578662807704cc02d8c77015603ec2df402180b631dc10b8399012e0b843314011a00a1aa401080111036204c04680531dfd0086802812b0a3e0164068879f0041008e63b805b023a12d410a402187e6036a009cc77015616041cc841b002500763c380c9003a000c09184770b8631dc0a6822d18e2085408e8c75022612a42f8814918da0be418d8c6f0f3a014a00ecc770f0e032463a8123023a1ba4376867d042a1eb401d80230042032463a870118e2007421681230dd21bb43d6805f0f0e024c096827b01c601c424381d918de2ecc642806304d210e42378c6c80770294069803b0836016a01dc5930e0231c409180d300b61ac4439809118de00ec0238430814b048c37486ed0f5a017c3c380930cfa04b44578b93090e07645d98c85014a089435640a58f7e17d459385aa803b001c08982f8803316ec22e8019014a31da00cc01d042e16ec32e807918ee106c1cc801906fd009663a83230049017e16682cf00bd004606b8011020502d600180b518f1041e0838c6e812f025c03c41118fd601e207fc111024d01e603c805a81b720dc31680db01fe056c12641619d6604cc401415f9d6604cc77583b082bb04cc7758e190bc6039a0adc41500221c320acc82718f103160628c78803b004400e4137802204da092c0110249036e00880da821f00440874157872631e2002c00518f101260248c78815b02b463c40c38022030a016c02d18f1054e3f78c7882a3172463c414f905e31e20a6c58718f1052e3e88c7882931d0463c412d8b2231e2090c6ff18f104561d58c788227067463c40e180220aa2064c21d18f102ce44a8c78814b0044414408782de31e200dc01b18f1020e0de8c7880ef20c463c406f95f231e2026c82f18f1004600887ee80330b841be401381c20ee2008c01118e231cc413401198ee0e6403c841b009a048400c8af918e612042dd8c3300de01e400c8c770b7601341cc8011002501be637882f00ee31d4496806f178a236c3c18083010e104c2ba408398de31b4467812c80ef31cc6378079090216f463688cf115e1702009c07918ee0e6409980970b02084c0b580af0192122433182d30082091c0094011801e004419e837e809b01e4026841b18ed01360268c7500f231dc2de8c6d15ae31cc0698481023a02ac2c083990772172450b8c33003201dc45e85c100360db4089839f0bfa2e8c32c8187022a1c64537407798ee02ac2c08213045e060445782a4809b285c63980790032169463b841b0156261427780b2803305246368c73003231bc4678481115e170200ccc73009a0064099857d042622bc0018279063602945cc80ad0f7220c4301884918ee02cc20d8399036100662dd814b029a006410e8c74809b04cc2be821308ba000c14b8509010605fc0268076803304cc001857d088205ac14e821308ba0ccc63b8773073202ac2cb859d012e02bc173866305b2153c031801908660b4c14a80130412097c1318710829b) (q (ReplayFast.packedGroup 6 0x123c03580090a0208540068005000231dc225858f0156106c02982d9090a1c1405083c30529002610a8005000204cc0088c73001631dc007839b0fb60ccc0b58663086201ac176848f00f2163c055841b000e14b42258013001a014c16c823108f60024038806e802700440058c77001e0e6c3ed83330a5a00b427f400f80060004002801118ee05ac0058663066600b4340400b80860002003c011000a000c0008c6d087203941998c7709fa01fc1cd83970016001c65282b305f2085402a80ab0b1e004c029823b05ce005400085b3066631b421c80c7001e051c27184f309290056299845f02ee151c271848c802700140008c6d087204e411982d30212031a005c003000a00046368007055a039421c833318de0ae4009800f18ee01fc1cb853300f208fc1788015115e024c00586b90e5a01dc002860b17460a940b9846d00ae02b44958b1d0ebd005604880008027000c0008c6d01ca10e419984fb09fa31da007c005000231b421c80e500ce148c082803c800f000c000800518da039400f82f908720044199829d002600140008c6d01ca001c00f800e8027148c38a8067017e02f422f80ad18ee106c055858f00fe0e5c299840700f208fc0bb805500f604e416c824106720c64173888f027a137c023400f800600040088c6d01ca042c20381450212040400a829d115e31dc2c7860b00aa003c009802b028e0b9c0c0863f01ba1c143e08b9b07821fec1754015800a00040018c6d087203946378967013201b42918c77020a01fc1cb83e880271fb4002400f800a0004636843901ca0be4011895b05b1001e0088003000231b421c8333000e039463b84fd0061001e0038c76801b0004056858f0156106c17383190e0a04ec07b850e800f000409780048007000c639400598e631c40524003826a0072000cc73000602540078b9300022ed404d876700c1000602d800518da00346378001010e13ec0038c77082e0ca463a83d508720fd44168624801f31cc0078c7100c5003e0068c6f000e0014636804b00b6000427d84f509da16e42d98c77082e04c41568653072a114c169843105ba0c9c3d880d905b20d5c1e1856d01be065c26086d518ea00640ab400198e622bc0008c7518e6013402f8003176a026a000c00700b60014636800d18de31cc63b84170652000c21c852d00da003c6388131055a004c069809f042a164c00a8001072e0b740378081021a17d401d83690ae10056032800d18de001463682ad00b631dc098896708720d6c2b387db0aba020c1ea4013801a016c0028c6d001e31c44b38c77000e0ca400a400f98e60222006cc7300060254026803e801731cc45785c0800b00b4002400998ee02a409f4005800a00247e44005811a000c003805b001a0c8c6398c6f012a14b400281b9009e21041768049012e0b52002c00318e616145c98005205a40bc542860b00820bfc028802e800b31cc0018b930266085402d802718e202341dd8e9f001a001c63b801720324014005823d0dfa3acc7758f01064602bc04285cf1e56218c07f902106f205742f48761122e0ff425d88df0026003c820879f084a38b43598005211e017470c87310f120ba42c780450c16018431a81811656176c23c8057019a00a437d400f826605740138761001631c411e89170dfa02347598eeb1e0231dc003805b001a0c8c6398017015e02142e790050ce2016407f8f2b10c5003663a8075000500160028c750013027404b4005811a31bc0138c71032a016c2948c770266001c1918c73002e002401b800f0036027410a807d000a00340e081bf09d21f6c218862b014609ac034838903c6128c25e82a700420c1c0ee8c82801b001c2e3805a800b31cc00b8007000631dc02d808d18de00dc0138c7100fa00945c982150776105c19180af0d660654294800d085e01cc3ed843b00f20d440f7803908da0014019808f03021ce40454025800e016c1918c77011a31bc0138c7103720d7c0dd8107001a10ea007cc730d6622f400782b90b81003e45e8007000631dc02d808d18de31cc01b8417002e0c8c05786b3004e31c40ca85290162001c63b805b011a31bc63980370646005c057802718e20654294800f012e016c0138c71011a31bc0038c77082e065410880a3073609ac03484bd093e112413c8229076a02741718024801f1f6c21d803503de003c0dd86d7017203c428582a301e502c6006842f00e61f6c21d807906a207bc01c81bb041e11b400280330302047c5c9873901fa0b7a057c08d004e31c402d800712ce005600a8690811b31cc001808d00be00fa00bc019002d02b600c8476803b006400e40a780320322052c01902b1027e00c811881230064048409d803202d204dc019019631e2022c0190089001600c800480a300640288c78809300640244097803202b204ac019016100b600c802c812700640a8408d8032052a044c0190e01021e00c81208107006408a407b8032021a03cc01906b9006e00c801a80ef006431d40718032020a037c0190281019600c812280c7006426b405f803201da02ec01900dd013600c804c80ab00643c540278032046a005c00b1c5e04cc7758e190bc6009c00c86f91e01009e33a80270f25002e00c81331dd6386402e80710032002c3a680031c8a01546368e430e8e193c02e805b000e0ca40998eeb00de) (ReplayFast.packedGroup 1 0x14e31d463980070002030463740018002000c002813300220ccc2968c73000e31dc20d816b053a002c3318407001e01e41cd84310fb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000902000000824002000000000000020084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000902000000824002000000000000020084000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000902000000824002000000000000020084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 157, 170, 173, 179, 205, 212, 215, 231, 235, 250] 0x400088000902000000824002000000000000020084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
