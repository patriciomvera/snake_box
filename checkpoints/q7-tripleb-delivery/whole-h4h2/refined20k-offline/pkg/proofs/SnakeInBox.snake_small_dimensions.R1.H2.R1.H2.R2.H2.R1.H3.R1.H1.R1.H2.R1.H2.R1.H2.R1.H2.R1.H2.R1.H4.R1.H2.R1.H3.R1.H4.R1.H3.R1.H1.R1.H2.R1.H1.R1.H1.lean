import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437869) (leaf 0x11562326a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca19431845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762744d88b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x114a27)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd85a9248)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1161f7)) (.fork (leaf 0x114197) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x15a29416825)) (.fork (leaf 0x16629c51883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be344678cb)) (.fork (leaf 0xee1bc34867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x19e27c4780f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdf5b724c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10aa13) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2c45682d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21a433865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3785f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcd593242)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5b036)) (.fork (leaf 0x1422744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11d80a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b124a)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5563234)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1141d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19e32c6384f)) (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x18620c21803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b4758ab)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11f88e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12781e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b45282d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x102a03) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7)) (.fork (leaf 0x1422744d895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43284d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee19c2b847)) (.fork (leaf 0x1161a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4748b1)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12589a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b22644b889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0x106605262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1a433827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10813f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c63857)) (.fork (leaf 0xde1ac2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b45582b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe05b924c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x118a2f)) (.fork (leaf 0x1021842c851) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1da2b45282d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1422741081d)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x20220438861) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xcf597242)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d236464889)) (.fork (leaf 0xde1a433863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6d05a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc05792f0)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd219c32863)) (.fork (leaf 0x1722c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e23c4580f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdd5b324a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1131c5)) (.fork (leaf 0xe61ac31843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11b806)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2b452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1bc33827) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x19222424809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba15422815) (leaf 0xc758730c)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10716f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a626c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf24e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744c895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437831) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2b45582d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181c7)) (.fork (leaf 0x1ca1b432845) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x5)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394628a5)) (.fork (leaf 0xf21dc33857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba35462855)) (.fork (leaf 0xe21b43282d) (leaf 0x133836))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe15c27847)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd95ab248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61b43584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6584f)) (.fork (leaf 0xde1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x106a0b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c69857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdfdb824c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1021842f851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21c434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xce595242)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6704e)) (.fork (leaf 0x17a2844e88d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbf57723a)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb224a)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb6565234)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba354698c5)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c6584f)) (.fork (leaf 0xce18c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe2dbe24e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2c45682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219c32849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5602c)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1da39462865)) (.fork (leaf 0xfe1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbd5732e4)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdbdb024a)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644a889) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x116a2b)) (.fork (leaf 0xea1cc2a835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10f1ed)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3446788f)) (.fork (leaf 0xee1bc33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10b13f) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e434839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc4d82302)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c32863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e27c4b817) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1da2f45682d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7a0d416825)) (.fork (leaf 0x16629451883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x122894)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0xee19c2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22e454889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x12681c)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b432863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x124898)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1341680d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63bc758cb)) (.fork (leaf 0xf61cc3583b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc8589310)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10c16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe3dc024e)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c437851) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1822844f89d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1151c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023c4778e9)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd8daa248)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x117197) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x103145) (leaf 0xea1941a825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1a433847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c4b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdf5b736c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842f85d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118629450))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17a2b45282d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3783f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xcdd94242)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x6604c)) (.fork (leaf 0x17a2844e895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d88a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d42a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb5d64234)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235469855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be33c6584f)) (.fork (leaf 0xee19c31827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63b47586b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc658523e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe25bd24e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x104a07) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x87)) (.fork (leaf 0x17a2744d895) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1942682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644a889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ea1d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1021e434859) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe05b9370)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619c32863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x17a2b44682d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c1081f)) (.fork (leaf 0x15629451883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220430841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x122814)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d633c658c3)) (.fork (leaf 0xee1a433863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x72064)) (.fork (leaf 0x17a2744a88d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc3382f) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x102159) (leaf 0xdd5b3364)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f4768bd)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1942a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb7d68236)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac5786f)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124818)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de33c6388f)) (.fork (leaf 0xde19c23827) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac718cb)) (.fork (leaf 0xf61cc3585b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe35bf37c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436831) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19231c62889)) (.fork (leaf 0xea19422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x85)) (.fork (leaf 0x17627c4d81b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf21dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21b42682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde19c27847)) (.fork (leaf 0x1131a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x13a2344580d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd9dac248)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xd619431823) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644b889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32855) (leaf 0x138840))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de344678c7)) (.fork (leaf 0xee1a433847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e43a869) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x15a2944682d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844e821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c841) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xced96242)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d234464889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbfd782ee)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdcdb2362)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1c61cc33863) (leaf 0x12b826))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb6d66234)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba35469855)) (.fork (leaf 0xe21b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4346)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33847) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc758723e)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe2dbe37a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622b44682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219c32829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x121892)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbdd742e6)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63d479873)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722844c889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ea1d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb4d62234)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19e32c6388f)) (.fork (leaf 0xde19c31847) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1021e42c839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x11f80e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762b45588b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x131832))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda19416825)) (.fork (leaf 0x15629c51883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd0d9a244)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1a233c658c7)) (.fork (leaf 0xd219c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xee1cc33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdedb624c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762744d893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba15426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x19626c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd7da8248)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63bc7586b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x120810)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c43786d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9e613c8ef0855709e477742a79256103c52a429f8a3a2acc28942998cee2bac33c42938c96194c33b428b88022952142c92b0bba09c2141c6370bf90a06296851884ff265458e899284fb3a3c2488e9084f73b6c29e8edc84f33bac0c28eec84ef177413142758f161e240b342739462290a138c67115ee19ca131c80b0c7619c2130ca1714d109763c3878502cd096e52887ab16161e92122c24514ad096652a8257158e0c7a12bc32314a9095616a82cf02b508d6170823484a71384271873e849f294450c87a284930f041de8168848723ec121424786ce0da40ad4245826e233c121c8ff02d508d616c815a8463227c45181668457144c113c36506c6056a112c88914a904de52b88cb026e233a110c35506a2056a10fc329065e05a210acf0d1e39071e0e38d408427071c69f4211838e34f2107c1c71a7508360e38d3883330664628420b8332313a104c1991899081e0cc8c4a840b0664624419d833a310a101c19d188108060ce8c3e83ff067461e41fd833a30ea0d5c1ab184907ee0d58c2283f306ac61041f78356307a0fac1ab183907ce0058c1483e306fc5e241ef837e2f0a0f6c1bf178107ae0df8bbe83d303a45d141b7836e2e4a0f3c1b7172106e60dc8b84838306e45c141a996ea07040d48b6683cb07045b1406d949201b202eca4500b900ee524803a83c70fd452c41d5853e20d452d41d19406182c3c641cf8e922bbc3a341cd86be056a0e5ca5509be072615a831c838f34d40008d36838b24f449f8166837b294c1828039061906c65cd8b9d00b7183402d8a56835f187452841ab983205c460d419d986e30e40cdc6c314a104466298c55022229320cccc4502fe311a075cc07180a2a645ee40a7814e2fc2005c00b18022fc40cb800b035a06fc60080eb176a2f145ea800b037e03a460080eb18062fa45f58bdd17a22f0c0e28bb2832f2a545e440eb97e22eac5448bac8017071c07581bf178e06b45dc81bd175206dc5cc819b033206740d581af032e002c78d8f191651002e0058b36832f065c5a241af835e2d3a0d5c1ab16b906760ce8b6c833306645be419b83622e2a075c1bf035a03a40db81b917b22f6c5e48bc5176a2edc5d68ba517262e140e481a903362d945b38b6116aa03ac5a941c996ea19bc5b841c7837e06b40748bed17de2f740e18bd5178a2edc0e2cba317362a045ce41c397ba2a3c5e441c183822d440b68b528383066c5aa41bf977605f45de41ad81d206f45d340e9837e07040d681a903362ddc5bc8b7116ca2d9c5b08b5501d22d4a0e0c1b9170d06fe0db8b94837b06f40dc81b1171106f60db8b9683732dfc0018b80836f2e340b78b8e836306640d68b7a833306740cc8b6a833b06ac0ce8b5a835706bc0d58b4c835f06bc0d88f191e2e2c9a0d8c00b166906be0cb8b42835b06640d48b68833306740cc8b58833b06ac0ce8b4a835706ac0d68f171e2a2c920d6c00b166506ae0cb8b40835306640cd8b56833306740cc8b48833b06740d48f151e262c8a0d4c00b166106760cb8b3e833706645a3819b033a3c447878b1e833b002c596419b832e2cea0ccc19903363c4c7888b208337002c5974199967a065e5248b3880172914595400980122b9c005419180122b94005418580122b8c005418380122b84005418180122b5c005400780122af40054005800a29e4003417f800a29dc003417d800a29d40034003800a29cc0034001800229c40014171800229bc001416f800229b4001416d800229ac001416b9496291c5324169949229145314167948e292c530415b948a292452f414f9476002a0a5c9c500150526497800a8277215c003413990aa001a09bc851000d04d642780068267213400341319096001a097c849000d04b64238006825720a40014129904e000a093c8250005049636c8006823f1b4c003411d8d9e001a08cc6cd000d045e3168006820f18a400340ff8c4e001a07ec625000d03ee2fb800281f317bc00340f78bda001a07ac5eb000d03ce2f4800681e3178c00340ef8b7a000a076c5bb000503ae2db800281d316d400140e7800e16cc00240e5800e16c400240e1800e16bc00240df800e16b400240dd800e16ac00240db800e16a400240d78006169c00040d58006169400040bf8006168c00040bb8006168400040b98006167c00040b78006167400040b58012166400540b38b260022058c591001102b62c78008815715b400440a98ad2002204ec5670011026e2848008812f141400440958a020022049c4ff0011024620b8008811b0b2c002408b858e0012043c2c30009021615f800481070ae40024081850a000203fc27d000101f613c800080f709d4004407984e2002203bc0fd000901d607d800480d703e4002406981ea0012033c0f300090196078800480c302d4000405581620002029c087000901460408004809f01fc002404d80f60012025c0790009012603a8004808f0154000404580a60002021c051000101060268004807301240024037808e001201ac045000900be021800480530104002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3c02191c1f11e110afe15f8ec306463ae215fc2bf1d990e6e1cd8ec106463ada1cdc2bf1d950e3e1c78ebf06463ad21c7c2bf1d91084e109833d1c89084e0c08e528423084419e8e4284230604728420f841e0cf471f420f83023932104c209041e0e446b0420f872e35ba104c3951af9081e10382090722357a104c3971ad9081e1ca8d7a8403080410383911ab9081e1cb8d6a84030e546bc41ff83fe08041c88d5a84030e5c6b441ff872a35da0e3c1c703fe0ea469241ff873234ca0fbc21303ee0ea469141f7873234c20f5c21103d60ea469041eb873234ba0f3c20f03ce0ea468f41e7873234b20f2c1e50412023c617820083cb044462d41c18382081c0ff81f7185907060888c58836307ac1c781b103ce07040f2839a845729742a7822a889f08fc06881de874f37f46ff8343074d113652b86071216233a1bbca5712120dda1d0c54f07410d061b9899709e22952172c00105c902f60b88421018e02f2165ca4d005a0d02139c9bb13720b2c243411582e2045407180bc80130024139428382de0a0a132c1b504c9112e603868718090ece1d98ac9076906461db8a870761050e1f88191097a15d42c64141949a050454e81428893205c00489bd1252290a223ca5d0a362b5428b408982fa0222222c51b14b9110e2898a5c88831ea4528443f8f4e294221ec001105510ee4a98a5a8873220c52a4427832216321f3c3e714b110964668a5680db06bc036428780020a1a211c8cf14ad10664468a54882f221452a4415910e2952209c44d14b5103e0b880bc870b0e1452b4387870e295a1c5c38b14ad0e261c48a56881b05fc36f440b88aa296a204c44b14b5100e2288a5a87ff114c52d43fd8306142a0a3c14714990fde0a08a4c827b04f45264145828a29321fac1710d450c361868a5286170c2c52943f392aa296a1f7c95914b50fa60c88a3c864b0c9452a431d863a29521f2c9e714b90f864f58a5c87bf278c52e43dd929e296a1ebc9ed14b90f1e4f48a5c83f3279452e41ed8a2a29720dcc16f0bf9065e0048594827f29443d8825a811f07e40478c0f180a1a1c603408f878e07b45f8813f03da2fc41e3808f03722f8c5e581eb071e06c40f381c1073607945af8a7b16c104fe5ee8be1032e06e2047c08f1791017609f8a4c80b7016c02e43d5868e09241c6439b87362dca0f6c1ed17f109ee13d8ee0879f09ec76f43c783da2fea0d8c1b1173d0e3e1c78bae83e70b6c16f82d103e6263a1e1c99d134209821dfcebb09e23af21ddc4eb09b2299a067c0cf00ee077a198cdab066236b21dcccdb0f6e33721d7cdfd120237fa1d5c763031e05ac00281688753346c0da8d18874f243453443a58f4629421d1ca59151a0f9a184c30914a50e8615a8486873f091c28f439d94ae092452b834707da0e2a19bca51100d0a7e4dc8315131d07ce4dc8a5483df296c14d853b089907a6087823f0471070e528861b049d06d640a8a50836706d40d9815a837f102420581ad8c3619c20d5c29f14b90676380870302cd0666277833681d305b42e040d38dfa1bdc0b340a781a62932005c39d073e06640ce81b7186a06ac0f781e9001603a40d681bf182a301460b81c3014e2f2460386491739029e5d18bb7014e2f24603866b1759029e5e28bb317862f5c5f480a717f907a60f48bd103e603ac5f241ef83e603ac0f78be917fe002c60b439f8222317a1cecc7118c507ee0888c5c836f07ec1ce81ed17fe06dc0f78bea873b304c0f68bf917e230446038a9b180907b60db8be717ca070c0dcc1a9179906de0d481e917a506a60f6839d073e06dc0dc839b03510e7e0d88ba0873b0e3c5d8439b96e2177c5b743999a4e001c69443979ac600146b2439594a635c46b982df14b10cf671c82a71c750c8e5298a4d1d621344759427b84f63b741918eda84f7296c13d8edd067a3b6a13dc27b14b90e4e77e81911dfd07c678280091e0d07be0f48bd703e20e3c0d68bb483d307bc1c981b103d10e4e1c78bb28723355c15b8d54843b336c10e8cdc871f2eac0d78bac8707301460386930d2205aa1c0cda51b7236ec6d58dad1b3e2b2c6ca437f82d605f40b4437d94ba27fc3ba89ea85cb0abc172828686ef20cc469437580020b5c148828686e7265c589899086db296c09d813512a50dae52d8a5510662564099813b11090da631b863902cd0d9674784951d210d8e098812d06bd03e63a1811901f205aa1afca5706aa2c54468435994b62554587895686ab232452b41198e7e04643a14351868a0cec0b4434f90221b0439f41bd94a613440de43439bfa37fc15e891514ad0d060c7813c867f29744f18b1513d507361ad81cc83b7014c02881da867b14ac19cc32314b50cde15a847c866b293408784c102810cce49a893702cd0c8e500852f14b90c8633a80ff063f1a040b54319949a032c0b98144862b216c42e8166861f12342478168860f10ec21c815a860b295c4678b0f11a103fe33a80ff0ce10be64658a5685c3254452d42d59222245c0b542cd94b6123c066845085970ad452a42c9890e2a9c24042c78d2a1a5c534427b9db63b7413d8a0514ad0b166478ca48527194c325829305872bb433d42c191a6295a130ca1304c10afe76281831d8d0af66fe83c31bfd0aee6e78de48303391c0c08e4885573b9c15542b9959e146a156c7ab14a1)) (q (ReplayFast.packedGroup 6 0x6a20f2c4f503ca059a2f3ce9d1cf63a0a196ce8f02e63a42195c32b065a299a2eccd9714aa36e46dd83311b3e172e6bf8d88891b09e424182ab0bb1079652d89fd10620b82005c3bf091a079463a85e50b96002a0f2c1e5001517962c78c608bc7395421b8e56877f309c0538c28842b0efc52a8ebd137106c65268a53042a00c40d8455d8aba294a2f0ce2b07f238a22eccefb03e1172e0db808e8b93043c2e3c4df0965171615a84df08f905ce4b5896902d503360b980cc876306bc30d83b08b830ad420083b68b7f19dc07886708b7b297450c856c8a9b2944308854c8b771a0c3428a688b7319fc308867a83ab295c0ea860b05f116de57882c08b6b05ac2e883208b6729544dc85dd01a6148a2d8c67f0c2219da2d7c4e109650a0e30a82828aef285c2bb45ad880229544dc856a8b5729544dc85dd087116a6158828687f316a41fc8a528b53247452b45a78c3609c22d2c54f0a3d0e8e20083a280eb01d40b445a39b9615666f18df50ab1073e0cd81ce8b4309f474d459f905a10f22cec537084d166e7418e968383336c3dd8cdc835337746f88e0681d706a407581c08b330b7416b85728b2f36d46c48d9e8b2b18540b34593931626140fc45919d1e25ac748458f991205ec645458d9bfa0f4c6ff458b99121d8c64545898abe153c2b6457d996232e22bcca510d7e1d1c09282ac827f04fc52842d599b61ef466e41079bfa0b546ff40fd820e03f4211411d887e04741d24577936a002208bc2c1022e0be22bac2b308f904fe35f813e85d30ba4171815a8ae7067c0d0815a8adf32243ad8c8a8387286430d81c3023a10fa2b6c3c7163a0f922acc4c509d2132471084cd042215622b1c7af0ac515ae52a82a70bba10522b4c3f502cd159e15982c88acb05ac121883d11ed158e3da8a688ac337d4705455d9a860a746a24095812a299a2adc1670bb61d0a2acc4d71cc2154c2aace731d0e3a6a2a9c481071e09e424181fb0556082a2a8c7b302d515363d9843e8a97249430d85dd0ce1110652886bf0f6211022a3c67b15ea19d22a2c67f0c2619da29fc52d03d90ce629f83388a87226c44c8a68853b075414e8a568a7b153c2af83de8a7329341fb8a9f028d048e0908123039914d6308867f0cf914be37c86f502cd042e085815a8a5720bc41d843c8a4710e420a812f01f11476210841f02b510de4a0843714b9146e0d786708a3324cc2a781aa8a2f0314071840e8a2b0314080840e8a271bec4dc898e8a2305fc124450f837a2932285c9ff03f1142652681770a0f00b40a041ef94b60344265829b03de2b642044505851e0a1a281c2b3050d033606681448a0305cc0bb824889ff10d4219815a89f7293426580d1027b04f4555805c89f305cc0bb816885db29744fe893303f10bae17582ed02b513d649c893b02cd13ce41f843c83ab075452944e99c16383415e8df11ba63772245ce6b1cfd083e72d8e2f041d11d67018e1888e737646f944719bb237b2234cdb11b8d119e6c28d9a873336146d0439587320e5222fcce119e911766708cfa87270e4c6654455996a332a229ccb519a108161028ca482230444640445198ce3202208c11118f50ea66338c7a872f0e4423a8e0487230e442398dee87230e442388dda872308342348dc8841b07fc1d48db283ff079c1cb8d9c83cf0e440f381ff041a352a1c8c3911b0d079e20881e708ce3432208c3db08be33da1edc3ab08ba338a1d5c39308aa33321c9c39308a632da1c9c20508a2329a102c1fd040a32420fec11103fa31f2088c1f5022231a21bfc345112a227419d837e84df1d6c0c383aa84db09bc136405f8822017a191c4fb09f1065627d8194807f13ec01f40718aca01c201ec58b00790afe2c483da835306a424541c183522fd40e08393181907d60d481f506462fda13dc2bf04f5121615f84848903120424244e79d1a3a82272ce8b1d41138e7468e9e89af3a2c74f44d59cc639e2266ce631ced13267128212898b37ec70844bf9bf2384225ecdfb1c1d12de6fc8e0e896b373c6f344b19ba23792253cda71b7912966d48dbc894736a46df44a1841236420e3cd01038d127668181c6892733646774491995a3302247ccaf1985002e0058c9c891b002c64d448b97ea07d20d4c48b03522f3a245cbcb17c507c677a81f084173bcc0f842039dea3be20fdcef31df1023e0478c8483cb023c641400b811e002c64341b783ca31aa047c48b03f6082c101808f036e30ca245c1e518dd12260f28c6c83e33bdc0f842799dd209e213dced904f5121676b827a879f3b541e744839da60f3a15fceaf057d120675682be87373aac1cd438f9d520e6a19ecea5071d084e71b8212842338d410841819c66060419e8e408303060472744759bd611ce6eb84719b8a11a66d783a99b320e5e1c88d828413354410442079a9e081a100cd4d04010e566a481fe872308341ca83971a8e0e446ac4397872e359a1cac3951ae9071e68a81c683ef34440fb41eb9a1e07aa1cccd0b03cd0836233820d073234241d48d1c87330e64695446799e6117e66f845d99921156659845399461146646820598f207f60888c6483eb302c0e041118726044410281fd185630240fa41118222315a1c9cbf306472f2c5ef41b196c206c210acb5f036107c610a81f107263c0a0f8c1f11e15085610a83230726) (ReplayFast.packedGroup 6 0x7ae30981ea872b184c1ca41f78c2607da24ec6130939071e30981c683ff184c0ff420d8c260832382ca5b0a7603442048ad908251c0e4f885ba82ff05fc0b446e98dd2294a152c2a5050d1c064dc80d313351aee5178a310b7519b635d83f5023e1d2a2a5c09f0c7a152a310c2b50742019423e4555937219b2023c043008e0eb2026c3b7009a0eb2258c54f0abe0f82175c1cd02b60bac28143819b1236940ec84a31b9a12c46f084b71bea132470584d70422155431041d99b4a0e0202bc0d1047e15cc02b81d88df3035c05f85dd0db11a6649b86988afb33a433083b90af9073e0e7840e8deb14a42a7835d0346147a379c499093605a2378c5dd10160462377cdab113a36b231bc49b0c6d152e408854a884f149421344c38986294a122c24514ad1936002816a8c6f126431b448780ca121a30bc6170ce1091632682448d9f295c47d86ce8ddb1b041fa46eb89e2127c4cb43df8da20f7a374c4d11499184e683824d1a09023e309808f0dce31fa047c08f192d1b9e6448c8b155e31d2372cdc30da237022b4c4f50ad11b8e52a82a9076e022c12b450d867214341f04645805e00a40a346439266296a0bcc6430c8a059a0bac17902ea299a370c93304ea27ba0dcc60103711b7e52c834708021b2a36ecc6308a229346498c950b1e31d41d446db8846078e0f18a528d97296416886ca8db3034c39f46d7946a0674404863b0fcd1b567038e09075e37a423846c38d8603a2369c8030d0619ea368c36114b11b3e41985528d9b0fc453346cb87da0f9a218c5f7087910be21784310d351b2649285a68d8f077c54181e08d8b336c10c8cdc8717295c1c48a8307151b0e0188a528d7b2a4411c46b993fa0f5a35bca5d0a521a22249c49319a63312359c011002e0734157840107590f5e52e81f916160f5a358c6430c8a071226ac0c9022913365f885eb01d500de52d8403028a017401b830e8427084c26a4201842613320f5c1eb0401184e0478c9889ab184c26a42098c2639d2103c2070aba08246c946af840e363a356c2071b191a6e050869a8d570af452b81070ec21d741d344f189e229544df424d849a2932350c3330d411a7e00a869e887b035421e41e583ca296a306c63b0c19146621b85188d53100452c4009936e0022066c0cd149917ee06e85fa8c4f26e452a82b509e211f20e1c1c314a115ae200856a8a2f18ec40086830ce90406080851685b30b64217862686cb22541a8889d02fd06367478e9106ca06321bac41f06b60acc1ba42a1853a29141504451891211421dac34708020ad41da46a7868e17021e3ca19078d084671082108d4b177439f46a3848208ec53346a182ce034c36087710d311a7e27f85a88d3b29744508a030eea16f234dc0a302b51a6635783f48c071754301469786560c32324ca550c9216aa2b6c56d14b9192641f85b287d3282c1f4442b8eea1922214c4290856056a264c4c909991a566c08d88809707f410282c50b1e31d2024c0490096077230ece070303187470e81808d232584748405180a2014c0ee468f90121f9a346c7810efe059a2f3c5e7071d10f6199883108791a2e6d58acb1b5911d623a820e83b7022c0ed81688d1329740f68ad3088910562ee84148b03160452c4673949a051c53e81448cdf0424086815a8cdb034c4c742df85be294a335c1d9009e077a334ca51198a0ee46678ce48aab184c2aa438187021762004c8170011199e1a986658a5a147a331c28f059e16a2330cceb198a333a32fc1c105aa05aa0c6c49714cd06260c4818d14cd193e3098e72870f2afc1c3464d8c0e05aa1eec0a707b9192e3c18649943227ba14ec29d14a5190640483a48c730314526463782e6000c0b4463580060f340b4463381c611f2318ca57106227f4160462f9b2a36dc6c08466830f32246458187031e05a218fc67f063d019e02e806707ed18b633a8af30cf101a60ec806903b918ae2ee867481830304314c0d9081d189e1a482b30a09189604681688c4718f433245e3852e10222f0ca4d01a216de015810d00b905fe0bf816a83ab295c50181d48aa7295c2db8424842b085474484e70bce154a2d1c2150bc2178c6dd8dcd1b6a168a2acc2150bc2178c2ac4621842a154a264c5e10991083e2f185e1041d0cf610a833c830317840c04489877e12221cac55d0729079e1df855d0362079c6d042018aba08021edc3bf03620f6c67d42078aba081a250c55d094106de1df81b6822306c41df8110811f0efc04741ff877e15740d881fe87270efc0d8839287570efc0d883aa872306c42ae83bf072108360d883bf0aba08346e3441183620efc208461f83620efc1ed8cf4840b0efc0d8820483fb0efc0d881fc83eb0efc0d881f481d70efc0d880ea8923002c248448f8016123a240c215090109ee10a827a890b0854242439b842a0e6a1c7c215071d13562f184d4899b178c26642118bc20842109c5e11c4e084a30ec5e31cbd184e2f18e608c1f18fc32081668c1b1fb42fc460980ba00dc0a24605952e08e2301c6390dfa03a22ffc6ff053d17f64ce89a114d117ee06f85cf064117e640586fb0fcd17de45388a902cd0dfe6d5837f1b5917d666d821b19b90b7616b82dd02b517ce52e878314320f7a29ec53d0be31e0c52845ef946a144a2f6cc070d0e30122f5c63d179117a652b8dd5057a))) (q (q (ReplayFast.packedGroup 6 0x29320d8c1b1072237a41d784748b3f0324207459793e615b229fc83b0b3d13ce6d585431b5912be13a85f887eb1b041fa440b8816296a0dcc781037100ae0158a58895b0a9c52a80d30bba2044142834f0c220c542d944ab9b2e29545298d810662165a254c1290b55127e37b86c10d310e5e3728740837318640dc436b854e101439042eb85fe0502129c2430c0e0c1207ac831126a13ca042c83109e5011629586e480570e5c0158a5b01ea011417580a30da227f425484af095613c426f8a550bba02143688a35045e1bec40582ed06d6089a042c35d0b2602140cf848303d2066c0da8252872f12a424f84ad095e12ac2d742eb808a0d7452e42e5872e2952022c4a905ca0114051819f05d50b9607a802b14b612ac254875d126627f417287550ec10dae29f873e85cb12b425482e50a061d92172c55f0056296c25584af095a12a431e84df14aa13843ae89fd1266127c2788a5114322044281809f0142028c11f815b018a120c2ee819b08f616e4129874112f20514372826f05ca0daa3b2c0a30ae51d8625584af0952137c52a84e109e2177405080a30ec2028c05085dd10161cfc0cd848305d51d860f481b50e7e066c24182ea8ebb29742a781aa8eab262c37e86f70bee27ba371c5df0dc51d4e2c68169079b37f41e68dfe8e4708bc391473d834e120a39dcc6300951c8e241869a8e4316c42da471781be16d231acdfd1bfe163431a81068507180414146b790660c7a122c6cf048903d60158a5b01ea18f425486b7013e028405182eb02e2137c52a84e10bba24cc0d284a9093e12bc25584f103d208fc06281b5081e29440cd87870b721b643a08315114e14ac38b436d814e296c4fe893310660db41ee871d8266089238bc1450dcb1d6c3b1816a8d6f03d43c18a508c9320c42a94613849a1cb22f5c0e501c20c7c33d8aed0b61176e66d821919b9158e18f85fb0b9e157657a867a872f0c541cb40f5834a12a425684af095603d229fc19b0907031420740f594ba03d4062840f08f20d740d5447786ba06aa07ac0a314ba1a6c123844308ee0a1a078c0f101ea1d0a056c3150159106652e83530a7d00ae0158a58877f034403b439794aa177449280ff0c91021605180a109520baa015c0a3014212a4015819f05d500ae24f84a9010a034403b802b014602841cb84af095613c40f481b509be138452a85dd083222a445386d903360efa20cc4df14aa17742578419017a066c5288253131626141eb44198146028425482ea877f02f4175431386260f9a1cbca59095212ac37a42e5854e0132112ca55044a2bb420c423d847a094411c41cf912a05aa0a1c1b50d91033e15e8dd281631ecc3d88563112605aa056c5db0d8502ae11382e4810b12ac25486b714b901ee24182aa8057191c0154077867227f4209402b80561fb438e87790e7500ae068823f0056127c2578097028900ae1178a530e3a1cf445088a71152067436880d10952127c25684af095601dc29b8531028a01740158a51100e296426f84dd06ea29543a2818b0d3604842b98115039d01de5298a590952127c25684af0956115c0a180cf03be19ac05581450c1201ec03b81690e8a021405880ad076d0e063908716841f1b94391838080971c842f5804a83631b942f587210c26083c2ae81b1077e0e5c70c42158e4608522d1c6e50e46168a2acc7230ab111a6372846883cf1c842f5861303cd0f6e2f5872107b512d637284b485771b9415d41118bd604421c9c5eb0e420e4a1d5c5eb0e420eaa1c8c6e50e4217ac3098390882317ac208461f8bd61c8430f42058bd61c8410241fd8bd607f2075c5eb01d50b1639082c489231c84248400b8e42002c6568cc284f31c8c13c42ab8e460aaa3a8c6e51b951d3e3908caa8e9b1c8465447478dca37323a2ca590d9a299c1fd83e68e7b2964068849f095e1cf4126805d14a600ac3a2871d0f0629423a2c74506ea15ca3a2c71d01a2127c257805d14a600ac3048a3509521d14499840308ca02f405082ea8e8b1cdc22b866b061d1cf638e873b0e3a1e0c528473b946a17e239bc3390a5207e239ac03100b91cce068852908ad19de16186768e3b12a4255871c8e5f202c2ea86d88aa31b3434b45458f621542063c0c7081d083606885290825027631d89250a8a16d204ac403012a104c04e840283ff1c8437285eb03fe11a4392820c891b1c8c242848c8e5b2934065867300d6077a0b9c6f302fa05ca21dc09914b10f76053843b16320f72395cce719621152394c5dd13721d0a22ec45d03d51c9e27f851e80ef023403b81688be3153c2f88a5c8e4b36543458d968e473b8c2af8ee4891f1c84655848e8a5f3354330421b8a5e202c3f34063835e018c33d4219843608640b446b783461ada390cc9f034a328238fc09914b11c7652e81a30d6d102e2058aa308050c4e189830c8227193c743410b8226042a38dc45f072900c60188a4c8e3311c423a47178bd629342f6804a8e2b17ac5f885ed03f907d62f581f48e271ab46d141f58bda07d2388ca59152e0f9a319c4ff056a18ca170c0a701a20b82366c3eb0d9905fe1e6891102fd1c3e6d583511b591c360f58ce519f11c2e6d5836586ca36b21a4c34902b51c260d1857f0d79178e2f48180889f293411f8a5b01a2113c30481450cd601ac18785e302d11c1e35f875b0e81) (ReplayFast.packedGroup 6 0x33e410e81f703d61c2435683651b5636b46e982fd06a20d14299805907a904362f68a59149a294c2658e65047e33c463186bd01322fc45ee804b01df360463181b7011e1d3c26686dd0e9a32fc65d852f19fa07dc356848f0926071c2508c751c2a294c6f48cc509fa33e40f58d8903b236943a384a3096a15643a884ab021a36046c481d90e8e37a470a8c63036e023c247874f099a1b743a68cbf0926071c2508da5094612d42ac8751095631d452c8a5306620b4436f83171ba61d54077820e821b36543b38d9f0d8a07041bf85a281df1b140e08634812b29345298095021a04241138a5901de1e4204ac1a3006e1604526823f14a608e4059809514b103be3c98a58812b09b4038ca5509de1004038403794a629641bb8403059a03bc52e809509e200dc04a86fa806f263c4c98437127e24f43588a5114ba1e0c40487e7029e296c52683bf0ada08fc205846508c60344230870509e20a4c3bb87e9006e040c39785d50c061e6c3a1865d0caa196c0a584230cfa0524130403794b6178452680d10e6a00dc3c5861905160132149ca5d0f060a4a1bbc2cd01de025427882ed0fbe0b2a187ce8f0de63a42166ca4d080629640778095061e29445298a5b06ea03442308a5d0f06102414982cd081605b442e846308ca29542b984010f1e0424241430f81de1ae4528429385da296c52e8777081207141df81f881df29640778aa7149a0a4c529417f87a605fa161c721063e0b0a125c57107e2092a149c1a306ba028405184ff0a2a1e42077c095046603ba106c41d061e1cca077ca4d080613c410680950df60b2c16f840514b2068c1ae85030a9e294440380ef10b62174346857f0cce14640d58647132e27f44f787e7134226743f4826112320ddc14988070de20daa149c29308f61c8a149c35d075a0edc38881af121a1b6c04f829281df0254526840309e208342028a5906ba153c52a82b509b213ac20085c1075a06bc52888070df60b2c0d1835d047e15fc33385190356147c4cb89fd0f0627bc29089a1133a15e4213800704c224641bb844d121a05ac31883050aa603c4300894b0dda059c30780ef013e19ea202ca59086610d434d4403812a294c52684f1080629740b786fa866706741998996880702542788a4d14a61bec52c835d0afe1dfa18dcc930e990b2e4c98b19131d05be37484cb0c86265a04ac6a9149a08fc52984f114a2296404a8a4d06ba09b408487930f21025652e86b914b6034426585e106ea102403b840308c20b341eb8463127a025437f8103021219bc0e6816f05960c6c3c742cb8596101425642cb865e0b2c4088728812b293452d84cb01a2100c2328463082614dc16685e106ea15cc230823f0c0a1824339878b01660cbc03c83fb01291e4e219869a84db15fc1ae81a3149a08fc27886050166028405184ff04da068c526823f0c0a02cc277831b00e109b63c880c5022a025c132826d09ed1e46050869b0ebb0b7428146a994a21d7452a86a9056a294c52686b914b6034426585e108c2102420582cd08ca1e44084878f14b11e4652d8a4d14a6132c2f08a55056a08fc01b804d0f1629623c7ca5305a20734184832e8f170dd40e687818ae6120a204c43708b20f5c19c840888c311b4230840a8d73297449986b88ebb153c52a86a9056a29343ae8109021a294c02382548eff1ba426589970a32296a12ac2550d3d1d7652a84ef0d5213ac529807114b1083652d841d0419099e3ae839480e3068c2a782b5149a08fc1ae857f05a21a641d6804d008e028c036869f00e2031413382648efb09bc645469f844e1a7c0ad477b9b6a1d421d1ca5906ba0e8c52c42df85be29620c4cdfd1bfe1d4c1e883c903111dde3c0828286cb368c25182bb1b0237a46c4820f1b3e37f46ff85a3122e36ac6d184a3057636045298de91b12083c6cf858d06ca168a3b9ca4d0d36031419446cd8d9a0c2a3b7c80b0d491db616284548bd737f46ff858d02fd0f3e30885ea85570f3c155476b88ce1c2c234417f922e05fa3b4c3470e211d9e6ca8da31bd2318c5268a531b0236240ec8d9f0e8e12d42ac85a30ea236ac6d6862f067622540be87668eab12946f48c63149a294c6c0830b07da36246e98da5041e0aec2d183991bfa37fc1e68395122205f43aa40978126025c0a240fd8cfe03f433d47678eaa0e523b0c5cf0e810ca6526823f020619ca154ca5505520ca412b475d998a29445ee8bf10daa17b430f845f077232c23aac6d508bd05f66448c8b030e05f437242658d7a08e4339807904c91c266f48cd30afa33f40fb86ad199e33942528da319f236e40f587471b1212d46cf85a289fb32ec384426d84da13f22f0ca4d047e17822dbc5b714991cae0f58cbb19f21c266628669199e1caa312ccf903d50cbe1db804d0c490c26529802d065e0c2236acbdd17e217b41c9448d9bea131427484c90422135c3278e871d360e3c246430b8616294a01dc5df0075167652985510d9a1672143c2af050d154652982d10aa11a5e026821e884f294c16886968497092c21346978d9a109c34b430d89561d42185c30d14fa0c2a34cc23f0e1100de5268a5b01a200da0b9ce8f02e63a42067cddf1be21b540678e068c3305e40b385d701d102ae055815a8c2f0cc46bf42e594aa0b942ee89250c2d08361068a5a8723119c234402b8056)) (q (ReplayFast.packedGroup 6 0x14a4335820c8363193c74384e71cde3a0c74e838f04f6080c0f882ab067a3a5c74c832d0916162c2f681b088c310d4219869b14b1117e39e869a86cf0d9c2d440578026003c3194015817602dc397400d802a003402b44318176035c218444d8842067c26a4207893a081a0e3c1c7040d10f624e84a084f3071c250420384f2080a0fdc27903f5109e3a384b488471d1c6f1441d8e8e3782047c08f0e9d07de67f81f6882732543a6431386262962205ca35095d102651a86e0810b227c042440589a21cd20c4c41d0311100e05d843c85fb1fe417e424b899e092a1fdc771093d0f761ee8a5a87d31ba437540cf819e17a21caca510c36190204ec8090139087630f8394842f336c66e821d042e154217ec91b07d10bae17e82ea87b7339422e431394a60b4418942e590160b9206fc0df0ac507ae1ed81ea87ab05ec339431386a60fb418943d19bbe0d9423943cb9bee0d946ee43c9847e068c11c43c5863e157419043bf858a114a14cc57f06ba294c20082d10d960c4c1df86db0c7a238c14c43bf924a236452a86db05a21c421ddc6dd0e990ec66db8750870336240a8437794ba024c1eb43658dbe374a1accc891916061c0c583c507960eea1a8c61509590d1615a86968677087c185414b9022052a142c811050906460c883b707620a9c13843238772331a18ccbdd18c629345f885ed009506a60d48180862f082474342cd813e2962149c89506760e540be876d08bd0a2e5ee8c63070109b66c08a5314aa365c198839084cf15bc1bf41cf9b5636b437781ce842b1744316420186fe0e420ecc7510d1618ba0c4c57f0de905466cf877a829f13e40ba83fb0099052e36086f8829337f46ff83c907a2299a09dca5d0a9e11da086c16518e903be09d871c816710d4219869a812724f412e8283038901c652684cb0b6d00de01b8071146a297452c854f0b020d740d58433086a1a6c52c407194a22934038810914a6024c52c810d041d024e526809300e2042452c80370b0e294c149810319e23a8c1078ecf1cf611647478bf114b2294c6318a4d014202640598bdd1cca17b402580ee821b2964219869a812f33f40fb407194a229645298097033e083c5298037012e29642cc810d034206942c380711d9e29740a7809319e211bc22c846d01663a3c73d8a5b1cca27f40a48a130ad905266c08bdd03ea1b743a68c63036e023c3a78cbf198a334c2be8cfd03ee1ab42f6848f0926071c2508a590b0e3854526823f14a637a47518bf1009613f467c81eb1b1207646d28747094612d4077855909de142418c875114aa36541b28d9f1ba636d41a383ed049236ac6d680a50e220ec444d82a70d760a62086c09f14b102ce2f0851c812f294c01b8a590b0e053c2f680711d9e2f740498a4d047e33c463184f11d461af411c8bf10166012c04b803714b2161c526823f047205945298a59006e161c0388a4d047e0284051851d1cca39ec22c8e8f029e2f7463185ed0d7a2fc40258ecf19e23a8c0774097841e031424181010ce6025c132846500f209a473d8e8f064603bc27b8e650b3a14c422b4071949a08fc0d1823904da02cc0384095949a062428387528127294401b809514b2161c7678a4d14a6132c7328cf11d46024c08481030e3e17b404f8215041d024e01b809514ba29642c38e15149a294c2658a5b13fa28bc5188ecf1cca1ba46788d8118c606dc047874f091e13c4751814f17ba17b40fa86dd0e9a32fc24981c70942043413f8093034a067c2b68cc5142639ec669857d19fa07dc356814909de027c52a8d9517e2012c27e8cf903d6052c7478459041d052e6d184a31b0236240ec8747096a367c2c38de90b4636ac6d6886310c2150c34180a50c5905266c08cf117ba07d436e874d18c606dc047874f197e3314669857d19fa07dc35686e904fe123c24981c7094217b45268a53099639947518c75029629546cb83310dbe368c2528db91ba61d1c15d826717e20a2c100409389e2025452e86e9021a09fc16f8a53006e29642c3814f0bda2c747678a4d099639942678093047e33c475186bd047202cc16684ef047a054452a8d9506521dcc053835b06b21d1424b8e7b1d1e0522166cd8118c606dc047874f17ba07d436e874d197e17b45268bf1009632ec2978cfd03ee1ab42478493038e128452984f11d4631d40a58a551b2e0cc436f8da3094e374c6dc82bb0e8e13f431282008527027c52c428b80961caa133c09f14b108565ee8c63149a2fc402584591d1e39ec077414b90b621742ee825d069e0a0c18a410d94a600dc04a8a590b0e3b3c751814b021a067c107410d94a62964526820f018a120c2328e7b1d1e0454086420f814607343c842019c2a36045298de918c6293452a8d9709560cc436f87511ba637746f18df11bea383426282010422193c10a8e6f0302033c70384690b1a0f34233818704cd053e04c8a58829739ec22c8e8f006e025452c85871d9e294c75185ed029613bc2768a551b2a05240d2828302ae034c0008772829739ec22c8e8f006e025452c85871d9e3a8c08681a5033e0a0c06980010d3505266c08cf118c606dc047848f0e9e296404f84cd0dba1d3465f8493038e12845f88e15149a294c2658e65099e024c11f8239013208f40a88bdd198a0ca43b9804b19a6032c1ad82d709fa32ec2be874519fe) (q (ReplayFast.packedGroup 6 0x19ac14b8074878f132c52e80d1046608bc11183c7067227f450180770cd60a5c03a43c794ba228451a83c714a100c62658a5d01a228d452c80a1014608cc1178223006229743c18a5080631bec018837502b6031c0cd8a5110121134020403194aa141c0b8814700ba00c430185f705da113c28c8a508a0f028c0e682870d3501062ee85068073191412c80410071146604987368853182c3114125885a1462078c6f101e1047e08f81250f1903de07f867501ee05aa1c1c54f0e4d0a464928382822f045c160890f02d5089e214815b044e0a1e14882868a631e0c34745159266145228cc4c10a3114a62af8a190571146616985c683f30d2c0fc447794ba229c23b451593fe0ffa230c2db08c108d626082350419141e4dc873e8a071f943ef83fe81d3173407444f7877a0dfa042c85b01090776117822303b9035e28e859e817f035c05f80a701a215a452d44d58062294a106c1050b5d072e26a81ca8097012c52640b785aa2942056c0b7015907ae10681ea8647073419144ab8f061b5a20ac19d09550dc63f68612840b08141b8405b90ea016a0a3c779028d05be0b78a5c81b3036452e42b994ba0ae422143ff94ba0f8458b81f884331ef410c4265886609920dcc8a303710e1620a8a54803b01641c24019803a00640c343bd8046007c0c3429594ae0a541de838a80eb0ffc03a8144806b0c9401a831c827b04f452644ed89da295227ac9f70e0513b61a282b50649139e39d8a4c88cb119452e425794aa095c53f832485130a241524147946a183201cc039028d01d630480748237046c2c1842f0b5d13561738a5488f7106c2c182e708f5134652e83c7163617ca0e5ca550802072a267ca350bf104c60988139082d133619c852d07c112d604f8a58890f121c23e44ad8af629621b8c3710c490e36704818082af013c256415582ae055418e438780b201441c6438594ae0e1c1c244ad94ae014c1c384ac895f32e45288cd50af912b6029804f070912ae18a86188943100415a804c88d70b4452943df88d60cba1b8c1f5091231fc18d84fc86a729643538401068e0dc41f3420d8756083210eccc70439061e0c38a4c858b0d4c1ef41eb83ea122463f831b07520b1427e8cb103d63312245c4c10b9111ee25d85c88217042c26084b288ef29744fe84f503f1119613a81f885270d6c14943c794ba1e0c1e344618236160c259403382d2087c019832688bb39ec13e859a834f069c080442b8a9e18821e5c6911d1d0e4e2a785c4870720240d640578a9e015a1b3cce503ed08663dd864d04310c8e3ae815a8627277c4ec898e861336e4213430797ba2fc436a85ed05590b1e31e83ce855b1c6c1dc84468533111c1c983b90e350a2e52684bb149a08fc145429385c60a1a145c0d102890a0616a826b8bea11a2058c891016107060cd83968327294c1348cc514a2367c3bd819303820dfa134ca551b2e0cc40a8426585c60d9a12dc99904fe1bf40e2424f8e36091632f80030bb5080e30882ac83e3080c0f842178ec61d02106c45d064607aa105c09f14b1037e06e80de83f71abc6d140ab860e02aa002ccc514a232c463a8bdd000907b660382c71809001614584550009078619c89fd0d1105be0d1816e80ab00ac02a41b1867227f40f6419583f6082a0c9cd8114a61dec1d88dab1b5a0a4c233416f86960a02078c0f102d5050e06f8244821b19a431240af8eae1d6453440058e3607042fa8477180e30141c180af000a176a042c935010903d607583a881db36e420e405583462944166803700aa295424f40d986ba12aa02fce711d063a741c7827b03f6122c105405594b2015421984350d35015623d8a5900aa017c51a813a80bf293452c8055006e118406c89db14a2294c16883670c362044050866f00bd036652c846109b213ac23d8a5305a20d9c52680a10cde1a6c11f83090792031403c867280bf117c0cd824e80b7216c18a887708c9015602a809914b10156250893300aa00dc4fe864b14a1015601b8a4d08f613c42508a5900aa2954528893313fa28644f787850f0e0c5416580f50dfe097434c83c901da050a02aca59006e027c528849f149a00dc2788a53094227f44998a5909de068c23082d106ce1364275823f08f6286421588110c3627bc3c3810d0dfe034c1e4845f1062028434d819b08f2036402a825b0cce19cc13286cf0aa601e4134826b11fe065402f86e50e82064c2e780190486016c3dd81e0821b294c1988d971b0233c4526803709e212844fe893314b2027c18c8c6317ba07d4228847b021a0ea4209842b09fa18946c48d9f0ef6068c168823f041a39946588e7b09b213ac1258ea302de085c66283131ba638541d78a530662360467881b7011e2f740fa84510752104c65f8cbb19aa198404b86ad1b2e368c6dc84230796382c108800b092609e42528427097a13245f884550e3609b41e88e07030206c433f8607053112ae2a7844289432964059847b0275127e2ee88110d91043663a810d093b040c1e4430994a60b44125830906561b32245c2ab067a3a5c74c827d1cca122a246c4230919125e6fb8e0a891f32240c58c8a888f32c4662821c861315042908446837318fc0dc420d94a6132c184820c88f715fc52c447798c6293438d821d05aa11a63be8c8888cb1b0436c44639d1e18dc748420d81a2) (ReplayFast.packedGroup 6 0x55a10fc05914a506f652e843508661a6c52c41b9889213d41f040cd946a055c36f855f019901662678a3514aa11ac20082b5028e202c192831d0bbe29441318675011a06bc34383ad0abe143419f805906e2087a0d8c78314a105de04e842f14b1053606e871681f3010407c801514b608dc119822302ad0276020801514b608dc119822f0446027407c8a5901b224cc51a814d14ae07840a1815680cb09cc31384f11372019401a832f011a29420abc6fb146a11ac4998401056a294404683e7075a12840d7827704c6177c12c831d07d2294c10f82ff00cd053611b86df14a5050e2f884b0826b153c33240f9813e296204ec09d013e296204ec09d14aa26e437d8237046608bc323880b0bba1a942d5841701fe03e433a819b10b621745298131026a296406c840b149a1964329848300ee0d7a04eca59013a294a046c34706ba0d8452b808d14b9027600a8a5b028602741ae836114ba0234528409d94a2005452d809d045e08dc020814305a2100406c8933146a07843c182b509de12c424383b7009a00cc164408d946a1ae2019c08d0065050e04e82370802295c1a386ca813b29544dc809d149a08bc11b8a5514b203641198a510b56120c529885b10ba027c40485770c8e1e0c00a8a5b126628d405080a3008208dc34d81cd046a083c03b82b3053a295c4fe84b10bba295c4fe8809146a145c316867103221a1430a84ab0666196432985fd122a0d5203bc0a1014601dc34d40e38142028c34d82dd039a0a2204eca59046e08bc06c801514b624cc51a8a59013e02840518a550466191c11180e314a21a6c3c1880914a60c8c03b829d14ae27f4258856702860f744b5809c828719cc0a6409d92d21c8203bc28f064501060208a50805b00b40bb83f680c3365c3578da30946176415d841d1bea131426484d71c1608443278e871d360e3c13d819505560cf474b8e831cde060470383771be1010652c8647045e08cc11b801514b601840ab82310522028c04f82c3058a202452b80a100820b144048a570372100404e8339036227f403b8a5d0572091c39e8a4c813b16f404e8a5702e2037c121409d848e0ba41f383f90285010652a81bd013a175c0b886cf0082091c0d842438baa090c3248166858b202452b83c503c21b3a161c29114ae08dc030822f1142036215cc19b07290a4652c829114aa152a148c2b9046208bc11b80610a520e540cd8291046629641628a530cc61a6c2078638857308bc11b8061146a106452c4291845e08dc030801514b624cc52e854f057102760ab809f013908c652c822f046e01843c180d88443195c3288304837b186c52b82910586175c41988fb046207842a94157845e08dc0308a510c36202452c8157023a1e0c06c4157845e08dc0308a5914a2286406c40f18df6202c07380e1137203c42d784c11499022652982d107da088414785050d960c44185406180c2027c52c40618112297421b8a3500c20ce41ff878314a10186044801514b6018452e8a3511421344528406194b2022452e8a35002a296c11b8a5700c20a9c4928a5514a61b2c1ab84d114a10186030808914ba28d400a8a5b09a22942030c08914ba2c5c117839d044601840ef81bd0c8e294c52888090c361e0c21f85bf00fe0862044c08914b1032e011801f149a032c27c83288113028c05084fe80ff0ca40bb8a4c80c3296405180a109fe2964030869b00fe02840138a57014608841ce8437045e191c1118a5d146a10bc0ab87d307fe293419c80cb0112293452e8a3507fe0ce452c8a57067629520abca5914ae055c52e8a35149a032c0448a5d146a0ce4281853114a1055e52a8a5307da055c52e8a350672140c2988a5082af0e1c0ab8a4c8677294c1f6838702af294c065833a8113295c52983ed07162934185808b14ae0e1c0b4850f06e61bea02cca5700a201640ab808885cb1ba428441bd94a6005452d864714b2027c11b842f0df60fcc51a843703e6088c117839d0146028427f841f0da2228452b83ed162e08cc17281710f121a6c2668a4d00fe1cb41c3838b0616087c0458a5502d206f41b942e59142295c36f82e4883f28d42688a5087e7297421a84330d3629621cec39d0ef2297421a84330d3629621e3c3ef15fa0fca1bbcd8906ed0e7600a8a59078e02840518a5b09fe0e721e3ca590142028c51a84ff14b90e7628a8a5c86ef09a46ee4015802a107c210869b14b10dae0688608868b005452c80a301421472066c33f14ad02062af850c804f0204013815a818f293426580cd149900565298015018e0b4452c40c794a60054119822f14aa296405082dd149a031c0cd80e3066e17744dc86fb0e7d03360668501049200b429c42a5838a263a146c4b90b8d030e0618628802b005452b8237045e0a3452e85270d110a36146878314a10a36111822f046600545298a590c8e28d42fc8a57053614ec1b88a4d09960344304839c822b12e401584b2802b00540c48a5880ef157c50c844480eb10041b58a54802b293400a8a528083297451a88a1012617ca018c28d05490056111822f0466296403a83c7006201dc52e880b0df6034451a8171018e04540cd804114aa100400a8a5514ba28d4278897b14a2030415a878307ae0c9425886d10689005600a85f706ee294203bc3750d3501d62658a5d01a20ce44fe8a0300ee))))) (q (q (q (ReplayFast.packedGroup 6 0x147c34f85d5102202a4041867b023a02b41ec406198c606dc0478bf101d60eec65f8319197614bc005849309fa07dc103816d1ba629542bf8a5300c213fc5288287044e06cc05e819b10220e92030ca5b1cca29442ea88111b0216e433d811d1cf61a040838060815b244418f402f8bee29642bf8a4d13be276445488a70da2043c056810f14b215fc017810f0afe06d41e4402f805e0494529402f94b2078410585d714a20da42dc8189005d02b652a812514a500be1b485d7085a043c2bf8a5b14a613040c8820d062a16cc27886d9125224840bb80d3015a1c040ab83eb07e206b44ce89a10ebe062c5348185005d078616d8a5283bf0eac156821c83bb295c1a3829483b70d541fc83e680333224645801902e61d8a0ecc26903b21dea0e4c55f0a9e0f920dcc4ad085a147a0d8c77b07621c94233419789d6065a09ec301060604f20d6ca4d047e0cd20d3c7870505064616d857b096505de153871081d3170c0744169885a0e4a094c1a30251058634187f30851055e3608aff0ab5050e0ca858503e104d63dd8a50825b37f44868dfe82530d2c09a412787da2962080cd9714aa033425386170d59014e1688a52809f014c027838881ff295420081c881f726e413f874b0d820c5207cc603054903665098596811b24cc1b94089895e025a040c685124219e2017c4d309ba299a014c029005e0fda00ec249003a05a2032c4e708a900b60168a4c809b08bc11b804d010228d40324081809a08bc11b8a3501b22962032ca5d002210d4040404d809a0192008c01700222974219822a81031a6c52c4065845e08dc013806501b22962032c06508d62962032c02700820ad400a8a5b00b20a9c119822f044608a411b8a590d3624cc37d880b028e03045288069011a293431c81010906066c0de803900ca157c0408479074a0c940d781db0765019637d82b500ca128404486e302d102260cd83370e7d013652c80a30082005452d8059046608bc1118237004e296406c893305260a9c171835b07ce005c026814303c2295c0448a4c809b1bec15a82a7009a020c0328a53054e0c0417b83030b8e0b2c0a0806710e605a4017825881e310d40d340cd894612943928da2818707d41d4408794aa177440885350a45020e0418087076d02761e38a5a81171084061407383222942034c1a50f0608e202bc4ef00ad0146169828c8093334c674404792be2594534402594aa0ad42a78047004900fe40881ac804f009c04f8a58804f2964013846f00820164153846d008e10ec5ee8e7b002a399452d8647014613fc18c8add14ba13c421b8c63149a28d422c8e8f1d4611b423786fb0682263c4d0899d007e0234528403f9c2a36040fa8489011e17b45f883bb197e32ec2978a5d146a1bec27e81f70d5a051c6588a5303e6002c249843d1d9e0a9c6f483ad076e013438881af07da0fc46e9803f14ba202c51a8aed1242216c42e867b04ea1a0c0dc826114a100fe52a8d9709de0cc41ac8da3094e31d46dc82bb03d60c342464027886e009c02c8a59085e005452d80a1014613fc52e8a351252248432386fb0a260dcc42d885d081609d43f485fd13e20f845098a50804f00fc52c4025886a13fc0138025063900fe00a8a5b0082294404680a3014213fc52e8783146a295415a843700b20a9c1178223028e11ac192831d006a00fc250855f01020cfc0288049076a295a01fc01514b6028c05084ff14ba28d42358041028e02343c182b5086e0164153822f044601a42ef80a3014213fc52e8041028e005452d8a3508d61e0c3238a4d011a202415a843700b20a9c1178223035e19ec340806d00e600fc01d81610116157c040843f067e086452b871103be07741bc833a811711fc19780cb14a501a61d683b30abe0204045833f02d2295c388836f00d101de1e78a5080b3002411b822f02ae002452e8a590146028427f400994b2005452d800914aa010404f8933019a08cc11786470446137c03b85f10a9e0164529407794b2002407c8a548013002403b8a1714a100260048077819a296400a8a5b126626e437d8a3514a60b6c04f86471016177433a868501fe145c13b8127013a08dc119842f01e216d40968133025e03ec4fe89f114ae17f403b899b02e2294442e859481f7033452c8a35002a296c499814307de03e44bb8384819b049c52c809f1016027400a8a5b0c8e1bec4998a35019a144c13b85dd13720dcc42e86750a2e03fc529899d04ea102c32c8653025200240dc84f5081203ec0b381710cda1a6c2da8363086601da094c68507862942066ca550362005452d893314b2027c02082370466088c07c854f019a294a093ca59013e0284051809d056e010400a8a5b046608bc32382231272049c0948177146a14f410f8a59045e005404e80010d3628d4526812914b624e429e880b046610bc37d84830202066c0de80f914a9087e2f786fb14a629544c782d1080213c403284ff00b106f64dc86a482ef1e0c5284061865a01820a6c0db0299055e06c8a58813b02740de809d02ae10d4219869b14b1055e0ab809f14b1055e0bb8a350df6027421b801514b6191c40581570bde17741b9885b10ba145c33a89a1133a09d434281b904c229420abc647045e08cc00a8a5b0082027452c8437044606c410f8041002a296c04e8233046e296452a822308da) (ReplayFast.packedGroup 6 0x295c15e8561005e08d415d820f1c2a0844109834707da077452a85dd047e36545288cc5102218f4050869b0b7219bc06286c70ce607cc0358d811b12064c6ee8df10c3a092426582f11cca013c7378187043a0a641c8847108ea017a124ca570c12092402e427b94aa127c528427794b20b6c2608a5704ea0fb41a383e702ee29440a2c63d14aa26e408785dd047e20442d882730002216c34d85ad0b5610bc062812f001e07040a24275813e2962124c24905e60e2a139ca5513720d4414242639cf61392114ce7b031a08a202fce7b00bd09565298a5714b614ec0f78a4c848f385411542178ba6085a121c4bd0c3a132410d421f998a333c528870d050203d20c1cdd514ae08d40c082bb030507c674181f11d3a087a0c1cde9057a060a11bce7b046d05466c08150846f296c733827d0451080e0fd822e828739bc74d845d04060e6c03d814282a336240a882279b120334096822a830712dc113405f89ca017a0a4c14903060e9a118c695017908be34a80be844f132411840d7841608ba036c06d0bca035a111c4e5044d086e73782090436168410582228463158411842359b0202b2119c20f1be21324106823189ae08441058113045f07c474d821e845b1584115c4c9042208a626b8113044f082c74d8223832a087e1c7807a84130824271421d84123a2210dc64f1d1108666fb8e0c841f37d425f420d9bea3832005c00b0925082e767848084073b3c242407b9d9e01ea007c00f0f0105b604f8a58817705b4528405188360142009c00f0025012e03e804a808702ec021407d80ee01f20fac41b09c207d206bc0d7063507e614c876a83ef296416d83ed02ee01620fac4b908c107ce6d5870b05de013a096cde9025905063bd85e2825b13a405e8df4819b37a425f84b71bea0af46e981ca817b02f40a080cc815f0d0c09680ae83db301c3498c0483d707b414c41e1879605c453441ab8df626e416540af815e1aaa031ce8f1d220f2c2c88463065a25a44b385bb0782174403a80630765009e52c814714ba15fc1ae854f004e06aa0ecc35d06c20bb20cec19d03f1073e279877a826b0d741b083d681bb362c6cf81d8806b295427780348047337409a8cda8043008c010815681b7036c06e816881cf03940738168830336040e540cf819e0602046ca35011905b63d98202820b04140b641cb9b1203520d8c399036104ee27f813a81ab02d406a4137809a33c208ec0830e363604529839109ee07fa07ec13701fa05aa016c02d023906de01681b6838f0cfc00489ee836f2f740ba41b3996203d20d3c1d914a506761ab8a58804b009465884ae832302bc3a0418b87f20fb417c4185869a0d220bcc50b14b905d65f8844b023905c674789671d2105b62608190819f37a40674169839e294c1988a5482af1c3c52940bf8612050405f414f80ee318a016cc750059035607680d502831c946cf4125949a08fc1b5411d98c601f208bc7650c0901de03b831b08261b9c06141118e36061c3b640f5877e024406c40eb97e217b420840e394ae283421240b18162151206cccc50ed901b6036831b08261b9c07a402d805a31fc2098c6301e900be248802e81af00b408840d59b761072066cdbb084502fe6dd8426817b36e421140b98d5e033205ac6af1b4902b635680cc8157339c0fb409199ce1892047c08f197902260478cbe8017023c005404b8096114a041c04b08a901f60258cba80ef07d4228406f83ea1222036c0eb08a1007600e8a5680cf045c52b4061817202fa009c01301ad014e06c8a5c80930b3c143404381aa11da01ec8a9034d00ee2c38a58806b295416880fe805f124c04481c6805b03ac244402594a233141dc8048801300bc00485f70bae009445388a9082a0c540bc819d149a277c4f089d914b2202c10d89b9053e1c04087824d098600b42168a59006a294a016c6d90e5204640cd80f302d226e4405809f068a294c202807706da05aa004c025004e009445388a9033a00bc52689df13b2002437483730982294a004c02f001226e40a58a508013009401682a7001100d608284e1032100b601288a1149a1b4452981710a9e29640818223041e1a6c004802d00fa159c1598177065e0c0c033402f804a013452a4025805e00945268b1511421b445298a5903120182017c02f02e2296405082dd14a5009601788a9114e00942ee80d313720d3c5284025949a0094017817114b222843688a55080212d417380a101461a6c38880ab055e0dec52a82e70802043c2bf854f0396049426f847b01060a8401a82a3007a00ea012c02f02e229644ef89d9114222a445386d101a6009406980431372052c528404394b20b7c529817114aa100415a87110142028c12a82f7064a096427885df069e2942012c555062629542788401056a014c388832514a6009417b820e805f229c4ec89df005e010c45483150aa90186081854f14b215fc11f81a304960f2407880b3047a147c12f869b01c6083c29082b3029e0a743a28329016a131c26d83dd00c2125417d83fc80c3293408186050282097c0ba4043914200bc75185f714b229344ea89e10da2295402182d114a5010e52c8a550802153c15a83ad035e17042508a5102da15fc6788e151bd2082c1d183530e2218f40218bf10632024427f806d01d601bc1dd82bf09fa1894030822d0212)) (q (ReplayFast.packedGroup 6 0x2fe18480bf0662172a07ac04d000503ce2f5822c81df2934265814481af000c077800314a217b46588bdd029e32e46628ccf14b629640c4827d1c2a1a2c7518e6700de023c257800b18ea293463180c30412081c0268cf1043e02e40b68bf100ca02dc6c580b5017e39ec06b8de9196231d4107804f04561dec2b08dfd1bfe1634011891708d2079a077ca570dbe294a073c09f14b1008e01186c50c69036e118804e81af06041b28a528007000c52e80d70afe296206cc25302d5035e52c800314ba0284051813a80430084073817c815f2fc42f6806481030364055404f9bd204b4107822a8007000c51a86fb14aa26e40278a510f0602bc4fe8933038e284c50b82cd0bba18ec3b7803d029617e43cd83150fd202042fe899a815f000c00a8a5a8007013c6ca8a5519622f740a78cb900de023c2578c7519e200bc04b823502de374c15d81f313fa04d40778ea314b226e4499803b146228bc70a8a5101ae000c06d81ed0b162934631823f0186294c07a80af013e2962057c1fb03022fc424f8811007a077c6f48d8b01ba083c6ee812d1be2084410980af0dfe25c4069800110620b8473d8673042e066c07b8d8100bd02be75187291b0202bc1c880f280bf08446f4839108e20e3418b805f0446163418740f78166117a06bca5314aa03bc526819514a22044027803d1372052c18a8c631b2a2f740378cb1011e053c2578cf1012e32e45f885ed18ea104410f81fb093e37a411f81350076177470a81f312663a8c4fe802f046a05bc6e982bb01ae1bfc37e897101a617dc418852b05c2197c3398cc503fe02dc6c580dd1bba04b46f887071ba632c45ee81070c3a360408e805e81af294452a8195093e37a45ee806f1962023c0a78cf1005e12bc04b823502de374c15d8cb917e217b45268c750822087c0c080ef1022013c63181351c2a28bc518803b1d4636543948d81015e36242b08d9f198a07fc05b80f71bba37c430e805f0326035c1c84195813e29620a1c0a10cdd03ce30e805f842237a438c805e81df04d40278a55149a03bc528810f047e26e44c489731316294c408803d02961ca43b180f3051619cc30180a703c903be09a898b14aa013c0f9813514b229345288973131224cc4dc89fd013e177440881190c7a06542dc816b106603bc1f740b7816e050a0a2c19f03420dd42f0815a80bf39c410e80cd0426017a09aca5514a229642a58a55009e051452c81f3137224cc526823f14a629444fe816f026a06b404f8a58835b17741248811007a052c00485ff053e0c5405980d30a9e18f40008831080616e434d845f0aa60adc062819b00e619cc3a083d304dd0516526804f03e6294452c809f14a600f44088a550bba043c11f858313fa130416d89331372052c09a863d085e07142dc84b30056134c26e829d028a295418a89b90bba229c2fb80d30e02180c08c80e9080a05ac07783dc828b1ae40d1824b0792153c0dc85210e8a01e40d6830307ce05dc0a241f7874e18720f9c1f719e232c45ee814f197231d452681f318c6030c10f41f394a605bc6e98bdd00de32c4047814f095e33c404b8181005e08d415d804f03e629341178a551d462fc452c8e150bda294424f8de9041e296c0c48c6304fa399c6ca8cc503fe39ec1158561041a37f46ff8df1122e37740a180dc845f027c52c421b84fa11cc10c82110312086c1d78242843737a4066847109920e3410d41f394b2296c0278a55149a0716528819581a212ec11f810f013e1774051863d137220440a5803d079e0c54145805d09aa180c2fb81c502ce000434d85730026066c3a0853f0dc905be5288d9517ba01bc658808f029e12bc67880971972296404f8bf118ea17b42088a4d043e07ec017823514aa08bc63180a301422a5c31e816f03e6013c2a58811007a0f3c1a38a5307da36040ca8a31145e018c1358d8904aa367c06e877b04ea077a12aca5514b226e40a583151022152c6ca81fb149a08fc2ee80a301422a5c70a893313fa3a8c12a86ff0dfa25c406985f7000220c4295869b0ae60b8473d8673044e1b9473287410336004a12acd9503f629542ee8e1514b226e475185230d4a05dc73d819b0b320b5c16e82270cde09520cac347049214b40d180b30b4901ee737821d04c6082c0ca85e700f509d62b7816884d714b40d1838284ab004c73241939b02365452a8c750325092649989b9029600f435c8315114e15520fbca9714b1024e049803d02960a7a0f9ca5b0a7629340f78a528357385452c8a5b04fa399c0c4822682df05bc5298a5114b20d1c16d83ed02ee1c445268145898205120b7c09f14b1050e63a81f280b3296c733827d0285013e0278a5714b229742bf8a5d0a9e05ba027c04f04aa295c52a81f7146a06ac5298a5905be0fb41a3817700b108261b385f506ce02ac16a84690ed907de52b804f14a629641a381f683ff318c04141f3860e09ac38d40b7816e1c6a0c9c1ff0ade047207bc0dd0ef61c6c06d80d781ce197a027ca59152e013a035c20901ad013e5268a5304ea09dc751804f04ea09ea027cde9009e295c52c834707da09d41f3817714a2028431e8a551372177411f881104e6000442d869b0cde16ac1c280c5025e03dc3838672809f318c52c82d70b3237545ee806f1962023c0a784af19e2025c65c8bf10bda31d4208821f0302) (ReplayFast.packedGroup 6 0x296c20d8a530536003452c858305b606840908114803b0074529817100060634526401d801a29444088a5d007a1dd452982d907f629640b883ed068e160c16d8a5507ce06840bb81950bba26e418a863d014210bc2d681210bf610e4097816b056e151435a81d1033e293412684830982042c062860908f201ca006c00d013e2962006ca5d00fa28d45288bdd00de297403e8c6300ee022452681750a5e002c5f885ed03fa031c52b8a550246000c2c78cb1009602041038103000a294c0068e65011a297403e80c70246000c00e8a58811b3a8c37d812714b238546c0808d03ba050417285db07b633140ff41238f061832063ca5914ae0514529407d80fa295c52980e7149901f603e8a5080e70c84288807280fb29640638a5714ba01f40b7814514a501f60638cf114ae39ec529807d00761b7c52c8e1514aa0fb41a389b9010e3a8c6318a57057a37a46ea8bdd00de053c0448bf10bda00b4297800b012e081c11a82bb096e365452a8c75021a06040c9806b0bc6360406e407594ba294c01d86df025629544dc85dd14b20d1c1f68a31145e204449980f5014a048c0bb8273050a0f94316852b14261e6c342819100e904ae52a8a5914a60b7c42d827301e9021e529898913160b6c0528177010d01f652c8a5d14ae27fc3ba8933033a05e45ee806f018e053c0448bf10bda00b4297800b19e2025c1038c75057a37546f48e7b14a638540a28a551b2a08d415d84b702460b6c7518d81149a318c3898021032601f42f180dd8bda2fc45298bdd198a04346c480dd1b3e0a643bd83bd04cd048e529814507da03d40bb8273025612a2063ca53018e048c52c40c794a206146ca80c700762f7403785ed17e201b4044800b19e2295c15e8dd51bd239ec5298a591c2a0fb45268c6303fa05d42978097040e08d415d84b7031a3a8c0b68a5314ae29340818a59068e0fb40d381ad1cc9069e6f480c71c2a295c15e8dd519e22f7403785ed17e201b4044803b030a29545268c6302ea14bc04b800b040e08d415d84b714a606347518e7b034e06040c9806b0bc636541158e8f1d22164424d837f0ef6367c6c08d8882db32c4006813703ba39940c08cc5032605b4035822b0bc63a3c74880dd12d2093a03aca5914a603d40528074834f33c4086418d94b20b6c0c64185818e00ec52b86df14a5031e0638a5302462962063c0c71d462f7403785ed17e201b4044800b19e2295c5298a4d18c6163c0fe81750a5e025c1038a591c2a051452a8d81034e33c45ee806f0bda2fc4036808918c605d429780970016081c5298a5514ae0d1c1f68a4d020633c40d6810d0309069e00681b3030b39940a040c794b2294c16d8a4d0982046a00eca53149a130416d811a801b293426585e10206142411f84fb0196113452b80c7053614ec0c2838b001a0bd428e801c82af18d4122815683430b6434d418d8982046a0c1cd950405008e6f4820f0456013c2b081a70b1a0f34011818703cd036e38d80da80631c4c0188226815f00ec05783e682c3097c2ab8196815f297452c8a31145e37a473d8a5307d60fc41fc818d02c202bc07b415783ce04f62b0877b035201aa03fca59149a028c20082d1056a00ec6f48e7b019608fc0dd819f034201fc0e6875307ce07142b0813d1d4603dc0ab83228283295c15e8de91baa02b415d84b71b2a39ec6c481cb0306367c0c98e8f1d22164403e849b06fe05020e2c4c1023506b614d823f018e0e2a0b8ca59028b2a5c36f407b998a29445ee8171003207aa035c211042601ec0a2806a832b204431e83ce82eb2f7403b8174832737a415e8560816f02dc0b6cbdd17e217b404140ed90e6146a03ec21100d6084c13e8e651cde0874131820b1cf607c2035c21104260c5c111803b00d500860378077011201f42978097039603b4010820482af3a3c748845b09360cba0a4c3070721051613e8e64827717b45f88bdd197201b40db413798c601f4658821e826b113434d4071949a08fc068807106ea02840ad400594b600142268a5314b20dd434d412394b60dd4226869a806337a46c480cd0396367c115877b0ac216340ab401d94ae14ec0ad818500620072064c0c9033e103a06dcd8b01ba036a08ec56101ed044624e81b5058d041e3408214815708ec05540f78076091a07ac3ed0ed1035e04f8a58812726e42ee834f0bee26e40494005800a2a5c52c40c381ae09b2028c08f0015001652c8a530006296c002804988360144090812300921a6a05fc7630ec102be0a485608157090419540058006294c08380bf14a203dc6588cc5015e127c5f88ea3000604dc5ee806f1962023c0a784af1972331466780ab1b2e3604389800b040e04040018a5306620c24061800501e9041e36f8a5681ef027c52c40f5861a09b46c480b5017a296c70a8a591cce03d2057cbdd015d03d66ef8365043503ae5ee80ea81cf296c29d81ee80470af40118a5681af32c42c683cd0046044205fccb117ba053c65c85ed01ea33c46628ccf017e024403280e717e102fe06b80f500062f740378cb1011e053c678802f095e025c0808d9703f602fc18681fb14b629640c48e151bd23a8c07b86df1afe39ec0d540c39962053c65c8c75149a318c061821e81ef399c6e981811bba083c26480f6800b318c5268cc514a2001405b40f79d4637c410c8211046d))) (q (q (ReplayFast.packedGroup 6 0x204452e803d14a60b4400f8bdd00de006c658808f027614bc0288cf1012e081c2ee89b902e2374c2008331198a39946318715043e02e415d8019005a00041ad80d307ce18f41f583f11b0203340e5800704fe03ec18a817b0e6200aa021c2eb064d004e26a863d0d36180c1e780130bee059c01cc19b0a560e5a011c375026900665ee806f011e04ec297809700a2081c05c82bb001a007470a85ed17e23a8c6f48e7b18ea02dc6c580b501aa008c1078e8f1d2200642c8849b093225a40ab402d820608fc0248116800f3994006801d1c2a13243748a5d14a628c45178ea31bd239ec08180cb02c20b9404a802d0ac2041c108822b124208a400381e0803f177420082b514ba24cc4fe81d90962010c31e80ed0759006e006801d14ba00f43ba803914aa0fec18a804318c6293467889fd1d4639ec529823f00360dd407784cb01a2178409a801f068e01d414d853b008a293401e8a55062a177445385f706d2034c361814300b901162c4804502121a6a022ca4d01a2049405083e30d361474009808b07be115a00fcc7517ba01bc03b808902ea14bc04b800b040e08d408681831b2a07ec6628a551c2a37a45298dd3030236041078d8901ba37740968df100d618740678dfd1bfe163448b84690e16052200dc01d14ba00e452a83fb001a00f418a8cf117ba01bc6318077011205d429780970016081c11a810d030636540fd8775008628c45178e1517e23a8c73d8a531cca006c6c08d89019a007c16b8a4d047e040c0248116803f31d406e812d017a013c0358e8f1d220f2c2c880cf093601ec100401b9cca33c45ee806f003a297401c8a5507f6003401e831518c601dc04481750a5e025c0058207046a04340c18d9503f61dd40218e151d4639ec529801b03f60fec52e803d062a1dd470a8811114e27442fb819506d2034c22080e90089006e0298d811b12367c00d8a5d003a28c451785dd1c2a20447518e7b14a60fb41a380a502ee065431680630d06073c113401b9ba6016400d801f01960c3c63a80dd044d01666ca8a55030200c2024c1530ee500c66f4820f1b1200c46cf859106fe18d409e404582d20cb40a8404394ba24cc0218554807329743ba801d001a10046c08a5302e2374c5ee806f10220ad40248c6300ee02240058a4d02ea14bc21e8cf1012e02b415d810d019a36240e58e15007a24cc7518de91cf608fc02c803906ea03bc26580d100fa1784304867301421a6c28e80c90116066c3a980bb0ac201ac30e8df11bba09a44dc85dd00b61b643a088a7008900e6006801d056a294c1688401009233c45ee806f18c601dc0448a4d02ea14bc04b8a5d0eea36040b88dd3021a072c005843d015a0aec066805918ea362405a8cc5146228bc1988e150bda2fc449989fd1d4637a473d8e650072155c0e486d1015e001c247829907321dec6ee812d0102089a01cce65001a007415a8a5305a21004024881119e22f740378c6300ee022452681750a5e025c52e8d8102e2374c08681cb001610f405682bb019a016463a8d89016a0fec3058e15007a17b45f889fd1d4600e46628a5d0eea204473d86d113a212842a6846908c60a640d8804e807300e4000835b0d661a841b483e7035e17541fc813f00fe19ea01cca5d0eea00344fe801d0ada399415a8a53080201246788bdd00de318c03b8089149a05d429780971b0205c46e9810d0396002c21e80ad0576033402c823f00fa00e431e83fb0eea00f4408893314a61bfc58286fd12e2261c06981e51062100c05386b5013a04cc339831f00e61ce43cd867a8073003400e82b514a60b442008049102233c45ee806f18c601dc0448a4d02ea14bc04b8a5d1b0205c46e9810d0396002c21e80ad0576033402c8c75047e28c451783311c2a2fc47518de91cf61a6c062867300721ca40c78763005900e66c080cd0992293411f8d89016a318c678801d1d4637a473d8d97061a00e46ee812d044e37c41e5807b00bd02066f8806b079607da03fc68101f901f6050866e80e702ec05f816a80b3294c02c8e6506ea113434d4059880205845268103047e294c168801d1d46003403f823d0c0a02bc0a9835b0ee501261fd8a5d0eea00f4408893313fa0bb40ec84b106fa010c2fb863d075a034c2ea81af0da619ec34283c3132e0bf44d88260805b05cc079401d94b2027c52c801d149a294c16d84c1005a294c26082db0b0610bc2e4402d8236000a015c0610651007652c8a4d14a2294c0158a5b0836160c00682db021e045414b8a5d0092295470a801d1ba62f7403781f5029e02242f68bf1005a14bc005814719e2025c10382350576365463a8d8118c61c4c0158a5b04fa399c2f68bf1003a374c0068de91cf6294c5ee8cc5021a362406684c909ae03746ee812d1be2084408980590c3a033c6fe8dff0b1a245c0c381f88093160c0248a528057003400e807314a2293452a8a5d10221dd452c89b9140600ac0878a53098229541fd803d062a204452c82db1372177436888a70bee0654069836901d210bc03e402b8d72164c217810f14a6130452a8a5905b6160c501860b0b5e12cc352802b03360a740c5808701460d6c00781cc80fb29642c18a030c1616bc2598273023200ac388816b053a0fe41b181db02720892039ca5314b2160c2178a4d00970b4c245401d803a027c52c401d803a) (ReplayFast.packedGroup 6 0x295c4fe803d00b619dc2ee89b90d021a143418271125221e400c89950232007c2fe400594a600040078a570022005c00380050146068c2bf802305a213bc2a782b50802015c0cc803500260e7c1928159002a1812009c54f0332057401a400f80022964007843508661a6a007c0010346000452a854f0022295c52c857f06ba147c01e801307f60c54529801b03ae009c16b863d149a08fc00082cd14aa26e42ee8811002224cc01e800914a60f3c00786ff01a619cc01c845e801f29540de819b001e1a6a013c63d00220b3452b8a55093e296401e801300360fec18a860b0eea00041ae857f1372177440889fd0012294c0128037053a0754071818b123624641f381770b5a041c2bb862b02620c8405886830cb21afc35a8047023e1032012ca5500020b340088195149a08fc2a789b90bba2044499803d0012294c01286ff0032034c33982b70a56070423e40258a9e29540de819b0142028c2ba800f02b5004e0008a550a9e0044526857f14a6000c0788013093a057c0b285750d35004e5268a350df6004a011c25f0a92101c0cb402185a2100407f83e704b20bdc02a400b81c20394200800b03c60f9a00fc6b700cd005e1ae84ef08020ad42a783a1085613bc16885c1094200ca008ca590002068c2a7835d0afe110c00884350d35003e00b8109001d007603e8a588037000452981a306ba15fc2a78027149a03c424e824b04a2097c059851f01421a6c29081d705ba159c194809b0e89001652c82cd0002295c0428a4d001215fc30d89251432001424e81110aca06d40e186c90bae097200ac5210155003624384ec8017036452b4007801224cc4fe8a350c9500060008041000d000606b800114aa001c24f8a50800b249431e810680032944003801b00021a7400240018c7a296404f800700360ebc52983310d3a32c45ee806f011e33c46318077005e12bc04b849f02022fc452685ed0e2a04dc6cb81fb0612297400589fd143222842b6803b14b206943c287870002007c6e98181097a1b3c63a80151d4620441688e151cf6100400689fd1142261c00e80d2801b00842ef82a902fa0c34223800c80431b3c2d38547078a236408c8553044225f4418860302cd00366ee826d092e0f44006401f82e2294a000ca4d102208fc16884ef005a040c00082b10472059c0b185d5037e0c7200ec831086223742a9401b94a605c452b400d8c3a01aa005c00d001600140038a5d11421ae4528401585a2160c260842f0b91003600580070d3a2942005ca59013e294c0058a5502e2295a005ca51093e001e52c8a4d14a2001c52d8015013e001c00e8ea30036003401d8a5314aa1b7c6e983311b2e33c45ee806f17e2053c044800b1b0209e425382bb000a296c73d8023036e00940868097061a07ec0d5400d97ba01bc5f885ed029e0224006801d000e006c63181750a5e002c6788097040e007c11a8d9514a6296c1ba827d1cce3a8c6f48e7b01ce00b46e98c75057636043898021041e03dc2b0820d1bfa37fc2c68df1122e1c2c2348ddd040a0e0200fcbdd00de053c044801d000e296c0028a5306ea006c63181750a5e002c6788097040e00ec36f8dd300fa132c13e8e671d4637a473d80ef0bc2049408680a10d36360405c81cb0a3a030415d820f0ea6047200dcbdd00de053c044800b19e2007c0068a5d007a001c002801d14a6296c4dc802b127a24fc069831501f2006c12d402b94ba17744dc803d10221dd45018a5307ae229c2aa80d310ba0c5404986c107ea1d2c053817b0651007e63181750a5e025c103810114aa294c6788007000a007452d827d1cce3a8c6f48e7b02e2374c15d8dd31c2a04340c08233061a377200dc23f01a210140848070800f296404f800680331bdc06983150861001e52680070032013452a401994ba0074003800d13fa24cc51a86fb14a617bc42e885b08ca22a40098a50800f2a5c0034013902224cc4dc85dd053e1e14360814b00c21d2c0bd8328800f294400d800d14ba00f44088a53000e295400189b90bba293411f81030026293416b802c8027004c52683750059004e00983150f0a1bdc360806107aa1d2a009ce6519e22f74037801b1962023c5f885ed000e000c03684af012e365465c801d14aa29346318715043e07ec01782350306331404189b91c2a20447518e7b14a6004c6e983ed068e03d40ca81770ad618f42d5814d025e0cb432f80da802739946ca8003003a003452a8a53019638547518e7b030236040184007949a001c6cb8a53001a00740b88dd3198a2f74037801b196201440478e1519e217b45f88ea31bd239ec11f813b0a5e333c04b820702020aec00c837500fa045c0098c7500ca03ac04881fb0302083c00f4019803632c409d800714a605c46e9840105a20ad41988cc519e22f747328c630e2a087c00c8103005a055412b835b05d60f9a00fcde91b020c346c4812d1bba01ac6f880cf01861872009c1630069001e52685dd1372294c00681711ba60cc4662801b1962297401e881119e224cc5ee823f0276001c0d28785062a318c38a821f002608fc20082d1056a13bc081802d00d20d6c0b1815300860f9a009c0191cca0dd426580d100fa01740098672800f08fc2ee89b914a6003452e803d102224cc00383750996034403e80230296016c077805d002619ca003c00d003a)) (q (ReplayFast.packedGroup 3 0x294c21684e1020a2932002ca590002001421984350d35001652c8005000e18f452682cd1022037c0088a5713fa127c00080090d9e15fc529800f05a200f415a835d0802008400587110bbe05ac1fc803f0d7e23641608631053a034c13280550e920074192875b05d5001e00081a3000a15fc529800f05a20b3452b80110012153c15a863d06ba10042e0851f075a02a40d7871107d60fe4003800d09b213ac35180010a9e003c15a835d08020eb40d785c10afe18f40028a5305a20b344088a57002227f4004871107f2001c006802109e200dc2ef829d060219ec2a9868102fe2444014831f0dfe0462003c8111266) (q (ReplayFast.packedGroup 2 0x65288a590002000c21a84330d35000e00080030afe04a2001ca59000600040c48a5a800729645298005000212b4216800300962932001ca57000a2954008803d000e000c1fd8315028e00041ae854f14a60b6c256842d034606e4290852503a6075c5268025021e07a426984dd0ce601e43a240078002) (ReplayFast.packedGroup 0 0x809914b1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400400100000009000a000000000000080008000000860000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400400100000009000a000000000000080008000000860000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400400100000009000a000000000000080008000000860000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 54, 59, 87, 103, 157, 159, 172, 175, 204, 218, 230, 235] 0x8400400100000009000a000000000000080008000000860000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
