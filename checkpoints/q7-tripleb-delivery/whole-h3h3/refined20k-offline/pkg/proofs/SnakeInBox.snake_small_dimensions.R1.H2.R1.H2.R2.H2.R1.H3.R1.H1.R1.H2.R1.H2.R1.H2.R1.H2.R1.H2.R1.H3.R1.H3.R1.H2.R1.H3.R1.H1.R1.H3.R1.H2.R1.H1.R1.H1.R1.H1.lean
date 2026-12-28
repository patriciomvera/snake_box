import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a232463889)) (.fork (leaf 0x1021842e859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xda19426845)) (.fork (leaf 0x114197) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239464869)) (.fork (leaf 0x1e61cc31853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd8daa248)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a433849) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb9d6c236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023fc78881)) (.fork (leaf 0x18628c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca19422825) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1de39c578a7)) (leaf 0x1ba2f45089d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe3dc024e)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1da1b435865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc9d8c240)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f73ec)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac31843) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c440871)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21d42a835) (leaf 0x144681286))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdedb624c)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61bc3584b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc2d7e23c)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x72064)) (.fork (leaf 0x19a2444688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf8dea25a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x138840))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x104a07) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1298a2)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc2782f) (leaf 0x140850))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c244)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04406)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619431843) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23bc738af)) (.fork (leaf 0xfa1d439855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdc5b124a)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1b435863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11d88a)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7)) (.fork (leaf 0x13623445883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ce1a433863) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ba36c668cb)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021e42c839) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe65c5388)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcdd94242)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224446889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1a432863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17a2d44e895)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21dc33857) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe0dba372)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc658523e)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2744680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21a433865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10813d) (leaf 0xb5d64234)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10ea1b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee19c1b827)) (.fork (leaf 0x115195) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b264)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d234464889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee19c2b847)) (.fork (leaf 0x1722644b889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142854))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12589a)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21a432849) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbcd722e2)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x2023c460881)) (.fork (leaf 0x15226444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x17a2ec5a8b3)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x128820)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xe21bc35867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcbd9031e)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14224447889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1308b0)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x10a163) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17627c4d893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0xea1942a835) (leaf 0x145683504))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdfdb836e)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce39471863)) (.fork (leaf 0xf61ac2582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc4581300)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744888d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xfb5ef25c)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11a804)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1181f7)) (.fork (leaf 0x1021f43685d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeadce252)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c434831) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x123816)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x107607262)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xd619c31843) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd219c32863)) (.fork (leaf 0x13e2744d81b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x10d1ef)) (.fork (leaf 0xea1cc2a835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdd5b324a)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1141df)) (.fork (leaf 0xda1ac3182b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc0d7a2f2)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5702e)) (.fork (leaf 0x15626c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12d8aa)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce19c31847) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe75c738c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xde1ac2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x122814)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13e25c0f817)) (.fork (leaf 0x16625449883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e003fe)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2ec4f89b)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x148689510))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe2dbe24e)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xe21b435865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc7d8830e)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x18620c21803)) (.fork (leaf 0x15e27c4780f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a433849) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb7d68236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14622c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeedd63aa)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61dc39863) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1622bc1882f)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10a60d264)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232463889)) (.fork (leaf 0x1021842c821) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xbe15c27847)) (.fork (leaf 0x13225c4a889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd9dac248)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10e1dd)) (.fork (leaf 0xe21a432849) (leaf 0x125643484))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbbd702de)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023fc60881)) (.fork (leaf 0x15224444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17a2ec568ab)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe45c124e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1da1b43584d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xcad8e240)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13a2340e80d)) (.fork (leaf 0x11518f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1005f93f0)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346284d)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d81b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d432835) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdf5b736c)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc357f2fc)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x79072)) (.fork (leaf 0x19a2744688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12e82c)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb2d5e2ba)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1021f43d85d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe9dcc252)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c436851) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2644a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605408)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1121cb)) (.fork (leaf 0x1c61ac32863) (leaf 0x134838))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x17627c4e89b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de39c5786f)) (.fork (leaf 0xea1cc32855) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdcdb224a)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61b435863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xbfd782ee)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x4e01c)) (.fork (leaf 0x15623c45883) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf5de4258)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe6dc638a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xced96242)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a228448889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1035ff260)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234466891)) (.fork (leaf 0x1ca19431825) (leaf 0x114621440))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c4e89b)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e638c59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12789e)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc758723e)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4888f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f82e)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d8cd)) (.fork (leaf 0xd219c32829) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f4768dd)) (.fork (leaf 0x20220438841) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xeddd4254)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61d439853) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x15e2ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x153876))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x109e0c264)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 23, 85, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c32863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1422644a889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da3945686d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdbdb024a)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a432849) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbdd742e6)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x5)) (.fork (leaf 0x1922a444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x118629450))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668c5)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a859) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe5dc4250)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3582f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x121892)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14224446889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd260)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3746688d)) (.fork (leaf 0xea1a432863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ea1d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe05b9370)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11f80e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44888d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfbdf025c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb4d62234)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xee1d439863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd45a1246)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7e0dc17827)) (.fork (leaf 0x10e195) (leaf 0x152874))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1328b4)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3346588d)) (.fork (leaf 0x1c61ac33863) (leaf 0x110619430))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde1ac33863)) (.fork (leaf 0x1b62744d893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1161ef)) (.fork (leaf 0xf21d432855) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12681c)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61bc35863) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11e80c)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x6a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf7de825a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe7dc838e)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd0d9a244)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x4207c0e81b)) (.fork (leaf 0x16626c49883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x105603262)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca1b432825) (leaf 0x115623444))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da394568a5)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe35bf24e)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x120810)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21a433849) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14624c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12b8a6)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61ec39863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x10d197) (leaf 0x154878))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ae0e264)) (leaf 0x1131c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232463889)) (.fork (leaf 0x1021842c851) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xea1942a845)) (.fork (leaf 0x117197) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd95ab248)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1d21a433829) (leaf 0x125643274))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba56d236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x2023fc70881)) (.fork (leaf 0x13224444809) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1622bc568ab)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe3dc037e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xca58d240)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba1340e80d)) (.fork (leaf 0x11318f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf83ee)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346288d)) (.fork (leaf 0xe61ac31823) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xfa1d432855) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdf5b724c)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61bc3582b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc357f23c)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x73066)) (.fork (leaf 0x15a2744688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf95eb25a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c698cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb255d2b8)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1021f43d875) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe95cb252)) (leaf 0x1161b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x108a0f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c336)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a2644a893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106605262)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xd619431823) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1d439835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdc5b1360)) (leaf 0x1de2fc578ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbf57723a)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x87)) (.fork (leaf 0x19623445883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf55e3258)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1a433827) (leaf 0x13783e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1be36c6b8d3)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe6dc6250)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xde1ac3382f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb212423809) (leaf 0xce595242)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1541a815)) (.fork (leaf 0x16228448889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d432863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be35c4f897)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc33837) (leaf 0x144858))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12781e)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc6d8623e)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x11620c05803)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfcdf225c)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219c32849) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb6565234)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x110a1f)) (.fork (leaf 0x2022043c841) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea15429845) (leaf 0xed5d3254)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd5da4246)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac1782b)) (.fork (leaf 0x13e2644b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10960b414)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d236464889)) (.fork (leaf 0xd619c32863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644b889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3946686d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdb5af24a)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21e434865) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbd5732e4)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20238460881)) (.fork (leaf 0x19226444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e43b839) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1288a0)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe21bc3584f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x121812)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x16224447889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x101dfc260)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19a3144684d)) (.fork (leaf 0x10c163) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ea1d432855) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe05b924c)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc4d82302)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744888d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xfb5ef3dc)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb4561234)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148860))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613425843) (leaf 0x123896)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xea1941a825)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10760740c)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 24 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xd619c31823) (leaf 0x110619268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x114a27)) (.fork (leaf 0x1ea1d439835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdd5b3364)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x116a2b)) (.fork (leaf 0xf61b43582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc157b2f4)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5d03a)) (.fork (leaf 0x1962ac45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf75e725a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c31827) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738e3)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe7dc8250)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xee15c1b817)) (.fork (leaf 0x1a625449883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x131832)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda19422825) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1be36c4f89b)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe2dbe37a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3a472865)) (.fork (leaf 0xe21b43584d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc8589310)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21a433829) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb8569236)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc778bf)) (.fork (leaf 0x18622c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b826)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61dc39853) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x124898)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722d41c835)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0x10218428821) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde19c27847)) (.fork (leaf 0x1422644b889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12581a)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d21c434865) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbc5712e0)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023e460881)) (.fork (leaf 0x19224444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c698c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x17e2ec578ab)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe45c1380)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43284d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcb58f240)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x130830)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0x103163) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfa1d42a835) (leaf 0x145683286))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdfdb824c)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61ac3182b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc3d802fe)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfadee25c)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb355f2bc)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x112a23)) (.fork (leaf 0x1021f43d83d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea5cd252)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c436831) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd2d9e33a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744a893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac33863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x20238440861)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xea1cc32835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdcdb2362)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1101df)) (.fork (leaf 0xda1ac3184b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc05792f0)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4f01e)) (.fork (leaf 0x19623c45883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12d82a)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c728e3)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe75c7250)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcf597242)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbe15c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1035ff3fc)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e234466891)) (.fork (leaf 0xd219422825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba36c4e89b)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc39857) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc758730c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21a433865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11b806)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee5d53a8)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x141852))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x109e0c416)) (leaf 0x38c3986b0ce18e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac32863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722844c889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21d439855) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdbdb035e)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x13b846))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11d80a)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x85)) (.fork (leaf 0x11e23445883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf45e1258)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c6b8c7)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e434839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe65c5250)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21bc3384f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba1540e815)) (.fork (leaf 0x16224446889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd3f8)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xd219431825) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x146685286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639471863)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11f88e)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfbdf03de)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21a433865) (leaf 0x139842))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xb5563234)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021fc3783f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12a8a4)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd4da2246)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x10f195) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x108e0a264)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346584d)) (.fork (leaf 0xe619c31843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xf61cc35863)) (.fork (leaf 0x1762744d88b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4768e9)) (.fork (leaf 0xf21d432835) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12689c)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023846e8a1)) (.fork (leaf 0xde1ac3182b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x11e88c)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x6d05a)) (.fork (leaf 0x13a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf85e925a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ce19c23827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x102a03) (leaf 0x14785e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x129822)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xde19c2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd159b244)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a62cc49883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105e04262)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3945a8a5)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe35bf37c)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x120890)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x15222414809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746689d)) (.fork (leaf 0xf21a433829) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb956b236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023fc7e881)) (.fork (leaf 0x18624c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd85a9248)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xba15426845)) (.fork (leaf 0x110197) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ae0e41a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20fc09f42a193361ecc12b429f8e56290c396429d8c9a28d4325429b8de6290c3784299932a1e74146425584aa266a14bc467141211a214ac7bb0f110a4e421813e82c7058c35f89a084bb09744cd428f8a0e2692146c99510f6188c326426f85da09ba145c1570eae1acc3564289878e0f0c0a742878da20992142c94d121e25da13fc7a50f5a26c213ec941134909ee45888b3027d09e64d28757149604fc458894284ef257c4d242758ca22652138c655132909be175813c84cb1b1445986ac84c326643998a410e5d094629f8502846b23bc462423186da0dac09e422b842227c41064229882a22bc4d0422786d20d9c09e422586720cfc0a742239c3e38ba0cfc19f18f508860cf8c78843f067c63b4209833e31d2100c19f18e505ee0bd8b9483ff05ec5c941e782f62e420f2c17b171d07860bd8b8c8317062c5c341dd83162e120edc18b170507660c58b8083af062c5bf418f831e2daa0eac18f16d1074e0c78b6683a3063c5b241cf831e2d8a0e6c00b16b5072e0ce8b028393067458041c7833a2bfa0e2c19d15f9070e0708ae0832f065c56841c1832e2b3a0ccc199158506860cc8ac0831b2acc0d0818d154906fe0d08aa0837b264c3fc41bb932617ea0dcc98f0bd506064c8818082cb26340b2408b931a022a02ac99100a906de17384b4836b18c43c841b38d861cc20d6c4d105960caa0d5c68f0d2226c20d4c9a10fce23bc46341a78fce23bc40641a5991e0b34648419f98de0004638419b8622011418c41958df228a437b419395b22b6c044c0891339063e5af815716c1062e5bd8b7d02ff2664363817f1345061e5cb8b9902fb1b5c4cc417b971205b45c540e396962d2458e89e7163d002e0058b451665002e0d280e3033a2c140c88af703362b9c0cb8ad7030e05f40c5818f032605ec0058e2d1c56299a005c00b14e905ee0bd8a828327064c546418f831e2a6a0c5c18b155505f60be8aba830f065456440e3833a0644070819703322c6458d8b0916062bcc57a8aeb15c62b44561819f031a061c5518aa5153e2a4c0718a90833f2acc557819e834b06740c880e1165e2cc458e8b1f03462c545818af515c22b644e88ada83472c7c58e8b0713c22c220d0c1a1151e054c54841a1830e2a4a0cfc667132d067657c816915f50646070819b15c903860ce819f032206340c38ab5156e2abc5518aa5153e2a4c0708a90833f0664562419d832e2b4a0cdc19b03320654563419b832e2b520cccabd00062afa0cbcacb02aa2b320cac17d03222ae20bec18b02fa2aa20c5c18f03162a620c7c193031e2a2a0c9c193032a38ac7148a64832b002c539419382f62a020c8c17d031a2a9a0bec18b02fa2a5a0c5c18f03162a220c7c18f032238a47138a628323002c538418f82f629fa0c6c17d030e2a520bec18b02fa2a1a0c5c18b031a389c7128a60831b002c537418b82f629f20c3c17d150a061c0c58e231c4229720c5c00b14d5061e0bd8a7882fb05f40c38e251c46297a0c3c00b14d905f653d817b932229da005c98d14d100260048a27001505de0048a25001505d60048a23001505c60048a21001505be0048a170015001e00489fd0015001600289c1000d05b600289bf000d05a600289bd000d000e00289bb000d000600089b90005055e00089b70005055600089b50005054e00089b3000505464c9898f1359053e4c8898d135504fe4c78993135104f64c68991134d04ee005898b001104e60058989001104de0058987001104d60058985001104ce4ba800a8263227c005412f913a002a096c80b000d04ae40480068253201c0034127900a001a092c803000d048e400800682431ffc003411f8fba000a08ec7db0005046e3ec800282331f5c00141178d92001a08ac6a70005044e35280028223183c003410f8c1a001a086c60b000d042e30480068213181c00341078c0a001a082c5df0005040e2ec80028203175400340ff8ba2001a07ec5cb000d03ee2e4800681f3171c00340e98b36000a073c597000503962c9800281c7164400140e18b1e000a06fc0070b1a001206dc0070b16001206cc0070b12001206bc0070b0e0012068c0070b0a0012066c0070b060012065c0030b020002064c0030afe0002063c0030afa000205fc0030af6000205ec0030af2000205dc0030aee000205cc56f001102d62b680088167139400440b188060022057c2df000902b616e800481570b6400240a985520002053c2a700010296152800081470a8c000409f8536002204dc2990011026614a8008812b0a4c0044093833a001203cc197000901ce0ca800480e30644002406f831e0012036c18b000901ae0ab800080d3054c000406782a20002032c14f0001018e05a800480c302c4002405f815e001202ec0ad0009016e055800480b302a40024053814e0012028c0a50009013e0518004809b01cc000404b80e20002024c06f0001011e0348004808b0194002404380c2001201fc05f000900ce02d800480630164002402f80620002016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x267a222c445134105660ab815886ff0dfc4ce4383870626721c2c38513390e261c4899c881305bc2044387870e26722cec16d0d9d166e0aa807481d703ac4ca40f581ea2652076c0ed132903be077899481e703cc4ca403582a600d22ccc86f133d0b8e00282e2889b11344d0444988922682231c463134511ae23589a288d311a44d1446788ce268a2cbc1570d591656433899e8b27231c4d04591919226822c7c8cb134116360bb89768b1724f44d24589928226922c3c9391349161646089a08b07250c4d24581927e26922bfc93b1349141628289a484b309644cd425b84b6266a2bec677132d15ee0aa85e08af319ec4cb45778ce2265a2bac679132d15ce33a89968ae31e244cd447d8f0a266a23cc0090ae1074e23c847d135d071e4d0890909a611ba0ccc1d3038e2d4c5aa80e3132e2ccc59c8b23033215be5838b090adb18d44cf41c7838e2cca1fbcd3307ee34d22b4c99b0f0e291c3c5440393361e7420142ef85de0bc409e4567932a16bc17d4565933e219c528845e811702240454563978e1cf45e44553882604f22a8c0090ab615c20d9c9990e6a06ca08bc99904c2045c39c81508a6714cc55841c7838e2cf215ec2bd1be5153e15e8df08327064c56e45078a0e2bb2264c219042e053c15984c9063115360f889eb03e9152e670834119c5151e4cf887b07f221a4408813e8a8331540d18c528a73308c6008c088a6f1eec3c2453580020d7c27644b38c621e12232c2cb08d50f5e18c89c306290d362598a0d09550a0e4d082b70a5211120e6c99501ea270c07841c993420adc28a84448387085410741a383461efc4cc41a38506266a0cec3d7133906462dc8330831f268420784bf0889062e23289a282f7054c2ce40e1878a0f044d740d599c20d34671400b8a6a14dc0bd818b032e2de40c781c90386002c0708191033a2d6c5ae81a3039a2c245838b4b16922b6456d80d50c7a26520e6cae115ea07345848b4b15d619644cb41cd96062bc45808b1716562ccc5a041c383862c440e680e3164d07260e680e303922cac5a1800b16b914de0c38ba28a6b2e945d941d5830e2e820cbc1d50a6a071c5a1819703922cb229acb59038e2cf459941c7832e2ca459381a3033306345864197831a070c589418d838e14d429b8197033214cc0c6453783262b7a29ac50715dd14ce4cc8997155e16e4556453198c2001c6314525993a001464f452199560bcc656451f9abe0fd46b0451d8a3a26846e1890d1b8914766e184c11b890af615e8def09a637b215ec2bd1341146e70781771c21072e70b80091c3107260e18b170396141c0c88af28387072428d81930385146e2838af08a2308640f88509810a267211ccc150472305a283cae901422baa27dcb4916961a7c34c815089eb26741af82ad071113be0b4814e89db0b1417782aa89d716a437d44879b4e121c6d444e98c26168c2ce435d82fe02841034117933210c408b872e86a70d741a9814e89cf151422e84e588a6138e04b814e88bb05cc22e44e1841a081c0378180836f13440db44df89a6268226ec509134913664cb863109af1eec33844d392a2146c4d244cf932e19d408484cd8d020542264c215042e086c0a7834f094226ba25cc319033626842268445015e01e40a744b78976130c4d744a98ca62652253c79d01e11296290821b03e1128625d83510631127e10b815b03e9125e2398475029d122e06080c3027912262118421027911fe1fa83348213265c33a81090ce111ee112831288e31454207850c88df230c4d0445f90da267a22ec217041d114e103820d00de114610c814e889f1e743d0899507c6021c076444b8d361a744d8444791e223b447588ef02a21a5434b89b08887369c4798da8887707bc4e681f288631cac4cc44078966283c25642dd86c20b72202c53f0a1908a611484ac85272114149440393361b643ad878686531574194879d133510062ae899f1336188c3ce86d30f7e1e221ffc80f027d0fe64cf884307f10fee6fa85491bed0fe640788688793266c3ce83c8857b0af44ce43f790b621640a843c993361b4c30a87bb0f110c7e1e4831e87e714a41c043a991220ea21f7cbcd17bd0fb660a821d182d0f66341868506010f564cd86d30f1d0f4620b84d109550f3648a83a68207040c089813e87971cd436886af0ded0f2643d899e877f122c4d743af8db20eb635a86ac87531f144be439190620e421d3c4ab143612ba17ac4d105e90e8e083810f0ced0e866eb81711bb10e6e3ce87b304ae266a1cccd33079234d21c9cda71b5223e447d815087231a1445042a18f3a0a821c7c3610a110e366828d1a86e335ac0b78d6c864f37e419343379426142a194c55d13361854369829485770aec70143278576380218fc99f0c2e20ec43642d385a62672186c8ed11d626c2182c6170c9d0a2e36886c505150c064ad895713610bfe47289a285ef0bdc33b42fb932a1e7430a864e85ef28bc33c42f5881612aa174c95b0f8225f2170c9a311c2296c47242df8c22178216ec5150a0d0b6e28c850885b3178c09f42d78a32142216ac99f0c4621b2169c38514060e1a168c7370e7626c2167cda708ee36a215ecded0a5637ba15dcdfd02ea37fa153c2a7132d0aa63ae875b027d0a8e42082a2854f19c451a8672853b0a744ca42a5932a1e7430a864c8547)) (q (ReplayFast.packedGroup 6 0xc32373c06100ba03ca372c13f0d9605ea36ec7990db71b4c3c846d789b612ba367c47d148a16f2366c5a502f51b2e37086df027d1b2605085768d8f1b6c36c813e86032664130873b0e6e0c02360c5a702f51afe1898a01062d1ace10c809704150446486819a8217042c088857c875b1b641d646af9342163c2c887e70d760542356c591025211ba355c8a5114e04fa354c7e50ba91a9e29f85490b0d1a9647788f102a11a8e20a840b082e2684350c94f0afd134e27984d28d3f274c1c3469d841e276c108469b8a32134e269857e8aa710442a94699855a0aaa16dc2db13491a5e15782aa8d2b021c1c0452b905220bc237407b813a01ec22544d389a614ac4d04229914608a425f89a08d2322ac456813e8d1f0f944ce467d9a7a34fc1cc8d271a12344a142c99b0dc218e423e41b7897e102c0db417790f205dc3d6828481eb265407a89cf01dd19ee25f82e7096119e64d1854502f2118233bcd871b3919d66c38d98841335ec6ab82088ce734dc6a341d983b234a230ecd0f1a51184e6878d228c1f339c67e460d997a3342298ccbd19ad148629885208c13306c6174607983630d20f0c1e1180918165f88c048c072fc460541d783ae2f7a2ffcbcd17c9061e0c38bc08bf72ea45e045f1830e2eea100cba9177507660ec861d1a2107660e0861319fd07060e0860f19d107060d2860d19a506960d281c103b2080464241a5834a32fa0e0c5b10382182462345b18ac2181c61845618abe181460e455f83c2180c60341e183c217ec5f941e183ae16c45f041d7839e07845e741cf830e075c5de4187839e061c5d5439190fe05bc1c8407d87ea225203ac155018201f403a42df9082179c0aa87590bee0b7a1d7c157115a1d6c1d7451d913617c228dc91b0ff90ff64b387ee874325cc44b429192e617fa0ffc97111090236148808c81a70ff4069405787fa015a0c2c5610309059e2af8166831b06340ff41a1831a2ce40d0851d16a1073e0c681cf0a362cea15ec3a1057914ce29982bc8c770e8431d46718a6618ea337cda51b6919b66d18db48cd736946d946699b4636ca333cd811b2519966c08d908cc7353c11046619a62350a32ecd2f1a85196e6988d408cb334bc6a046579a0a347232acd071a35194e66e8cf28ca3337c679464f99be33d2326c1e7199114962928cc8833f30ec0cf464b987a067a305cc3d0c1519266088c248c8b304c613464197d22ff231fcbeb17fd002e0058bd883ff2ce40e7418d83fe063458741ff96162c920e5ce070395077670281ca83ab381c70541bf9c0a382a0cbc1971785002e0cb800b178906660df8bac832f18fc0ea81ff03ba06640cb8b768c7f06fc5d8463d837e2eba0e5ce0903950aee6fd82ba857b37ac15e463b9bd20af22a7cde70a9d18966f2854e874337041d045339b7e0e8228fcdbb0a65141e6dc850684433574110421f9ab6087a1b8cd5906e2147c6b2437186e235c230eccfb0c273394307cccf0c1b069465d41e79916079a292cc8d03cd079664481e483b7321c0ed4521990607620d2c2010a42149464081a5192514962928ca08a431484657419f989e067a305cc51033d074662681d08a83312c0e841c598920712298cc450381080630482010a62310c2a08c568a6314c46324609985a181e60c86059806180e5f785fb97ba16c65e581e19772075e0c38ba6839f2d3c0d041878a3a061c0f081d716e22d340e74187830e2e6a28ecb370a372c2c5904193953e064a111ca9d0325072e11181cb0a3638520e5c1cb1c39088e111851d0a36384a28ec1cb1c350e861d08dd50a3a372a1d0c3a11bbd14ce2998dd30a3a3722299c3a11bb9141e2838dd10a3a371a283c3a11bb50886110851f1ad108861b88d74843f087c28f8d66843f0dc46b942098412147c6b1420986e235ba0f3c1e70412069464d42098a4a32a20f3c521196d07960f281e7034a32620f3c525194d07962908cb483b7076c0f281a5192d07962928ca483b7148465941d983b2076c0d28c9483b7149465141d98a4232c20cfc19f03b2150462f41d98a6231b20e8c22103a2150462e41d18a6231aa0e2c21f038a150462d41c58a6231a20e0c2090382150462c41c18a62319a0dfc1bf03ce06645ba81da837f061c5cf41a1834207940ec81d116e506860c38b9c832707142838193038206840df8532883b16c401e8994882b10744d18415115226822fccdcd09b6373a2f6c99d1aa60f946aa44b393361eec25944ed800213b2275c73909d517ae259899a85bb0b744d244e982a613a21d6c157075917860aa809d00e9112e0aa8074888f23ac476844b088d0ea60aa807d06c601d2004c00907510ba600482e886df26941b78250834f00140d3426582ae0992143c157050d177e4cf8869147621c21d1c3a3132d0a2e459828a8bbb1e244cd40b782d202da2edc72f1331176639989988a17142c4d245038a062692230c4611345001e00387d48baf1cc44cc4381870226722eac0010fc5174e0b889208ba323144d045cf91c2268a2e6c8e91345172e47189a282eb05d44b745c9800a20322e3c8df1345171647389a28ad705dc2b540f181e226522e1c64d1329170632589948b7f193c4ca45bd8f16266a2ddc787133506060bf81808557000415541bb814206ea2d9c0030bad16b6438899e8b4321a44cf459f90d6) (q (ReplayFast.packedGroup 6 0x1c661f188088e0b0d2c4d74569933e266c38284b100ce26642b481ed0f42126c4cb456993361d543cc85688e0b266c4cf8631132d0f1613681ec813f00ec1894095815a267c2ae899b0aaa156427884f7013e0f1404a87050d9e18c44cb43c587820f1425b470593321eec4cb40958eaa070c10a809503e117e63d0879d01d600ec4ca40b1816202cc4d7409f80ca027c4cf899b0eaa1e6438c409f83de07b404f84bb01c1126e4cd89990da60a52200c9a1027e1a443b841e38d1e0e0208cc16b051102b6056849b133e15744cd8785097e26844868087132a17e44cf855d133602243c289a1010e26543118935126224ac0f1817f02f226644d186d30ae21ef43da87510b1e17142e587050232202c3ec41e3810e265427e84f702b2078c1078401133117e62fc89989017168c1544751932a1ba413a858d088d1c6638c856913311c664cd8631132d1b8e4cf847f0aca0a363188996815b15744cd80ad0f0a266c044899f010e26542d7828c853326542d7829886ef228c4af8944815b267c2ae84f109fa13dc173837706f60c640cd80ad029e1b8c04389948dc7266c311880b0eaa056c10b816b133207cc0ac86e30e321d42405c99b0f3a15a44cc47518f4215c22b6c56d132d14b6315852c81df03b402d80ee8d3f26643dc875084a309444d244f586be0ab434f84f4899b19fc2664809856e12fc188480783da01cc0f8480585620c62164c35f05921a6236ec7bb0db90ea604e83a89007243417384ae8f97068c2be4789932a186413a4283934212fc141474f81c62cca38cc1a3041d0c3e1878a0d062d0dfe4ce871906fd1d164ce80870fa614a438cca1107011c2e69e86651a9619a410f86710ff60aec6c687871b3e0c9c6d7851f0c490a5631882948bf3266c31185688be317c42fc874e8be326842fc8da10cde1f2c385422384462ed44ca8745163e17c44cc856307dd17b62fc85ed0f1233c46818ceb0e311c9e2fc87268cc717e438545338bf214ca31ec5ed0cc508263c485ed0411141e2fc850686e317b41b84521844618f20d2c71f0a41064e111871f0326069466b41db8e3e076a2b0c2230326158461a41e58e3e0792326c71f0c9906661118198830f064c1118186832f088c0cb41e18446064c0f0455f8446064c2af41c18326088c38f81c119f920060c982230be116c611181930b611ffe0c982230ac230ba0ebc2230326075a0e7c2230326073a071c2230326038a320c00b0c8118fe005863e83b3088c38f819303b119c62fc8670857b17e415e463b8bf218ea28fc5f90a3d199e3c486668ccb1e24332421f8bda087a110c5ed1aa208823fec7891af91fee3c48d7e8c37186c30f813e8ff3267c31588450b2914de29b899a8fdf06bc0d8813c8fd312c44fb84b48fc70fb461047e1932e035c2da84ce8fbf21742c147d789d616a439c87d68fbb0fd444782cb07651f6e3e08409135d1f6637d87d7947a1bd23eac03901d9182e0d1820c8a4b0cfc01d831683a31c7c2f687890bf230041f68605183e181c61c81d10c1607942928cc50ca633641c68cef0cb2340c3318d170cca34ac3348d3d0ce2352c15d821f0f0e35fc1938d8d0c4a367c6d7851e8fa72674043852906fd1f465a58687169106864ce8d0b073206823e7c1630d7a07d23e6c8a30d4a16423e5cdaf1b62110c6cb8d9a8eef369c3bb8da88f93064c11181cf07de075c2b18bb68f8f12b450e84ae8f870c4c3e0c33b067a26ba3dfc22505820cd23dbc081043207d23d6c54b19dd1e962a58cea8f2f17e46d0874d0cde18ec28f879385761e3e31283270f0d1e36479848313451e2e1fa832a8f0b1e7404389948017088c5d2878500151e266bb84151af1088e5b6816316dd064e0c9841d04451e1e70681ca8f0b06640cb46c18c5e16dc360477b93460b2c020c4d108c100de020803700691dde481890102a10f761ee83e7135d1dd634785de8ee70fd444783bc82f718bc2db817a8d171a2c2e247718fca11ba062c0c50b411c064ca86810b561c04342ca310b7d1a0e341868513611c0638089948edf242435e829a898313044d0476d858e0aaa1f2c3e513390a7e04e807481230a7c4cc4077812201da345c1270b8d1a26345868913611c666808d191a561c621a3c347029d023e04780768ea71cd40a847518e6e176a3a7cda10cde1c2c3a6cdaf1b620b3c6ca8d9a8e9733ac680474997a22f4c3a3c563176e0802263c4c70a4615aa0d0cd13031b349c69d40e3831a038c0d04745844600f40c9474399d61cf66608cd48e67369c4818da881e303c402180ec85a7267404183c705a50f3e69983cf1a6911a64d1818b140e11a2398cd891b351cbe0df81dc8e5b051c0a7472b9a16344a394cbc70e862f22393c9a31b2e0b3c3348d9f1b5e1c2a38cc6610cfa198c6a58665043e1c62392cb4b169205160a2814b029d1c8e68b87219a5634f203bc0770b351c7e63e82b918fd1c7626884b48e371adc09f47198cd235fc38587159b1a1c466cf8dae833b06740a7470b8ce2147c15d8625037e0c9c0ee47098da21b5409f470797ea30222d3c5a7027d1c062d5868109511bfe4cb867f0bea15f236dc9a50a321412296c5f70af5137e3ce86da820314b426f40ff820203fc2df46af93421a9435746fd93421af4486859087ab1e641ea42b985722672374c87710fa) (ReplayFast.packedGroup 6 0x1b0640886c082eb268c47b84a3024a05d24a8c7bb1335171617f8a4f0b89253615b899c929300fc01883149283267415b87448d9b1884366435399c20d4c671493f838a307c619493d86be04f249dc06b040d24e61d98a11076924be4978586926706841b841c5919207120d2c8c90349150646485408c972324325419f9192067a0e0c8c9038124be52585829253251c3414925933a053c14482b1070d248630b887b10e5247e0808582923b025c1db466f9b2a268c0f38d9f0be219bc6c486631b0a110c6d7491b922600221b2c365133924664cd86df0965245e0258206922b012c02683b28e2b330466d890f0c9e340c32a8d170cb234ac31e8d3d0cd221e438a8662921f336c3d6490b934a20ec2c349038c2a1e6c3c848ff8a5207b23c6c101129e07b2240c4810f1a053a30fc5b70c3d23f61f68c1e8ceb360c6c44585898a12fc2c245138a2615aa2e7c9a30b8e295c2e74347919236544d18603183e30cc0e28cc119aa33ac6808d131a4e34ec1b881e71b3e19bc3028609034a183430786130412362c6cd8db10a3e0af415d872f064e153c2838dab1b5a110c6c28674812b369c6d488fb012903566708ce301aa0d1a47aca2d0df1238e13288e30b2d1e563ca879f136123a63aa86dc80e3268c02084d100e211aa472c21703e51e5e03c844c8b831e5c2e0863511c9239e2fb857691cb09b412c40418082268a471c9a302fe0102470c21b042a26ba46fc7570eb204fa467c2250661232e34e821709c92326620826d187d065e0cb8bb5177d231e67c8cf706ca267204acda7012a36a230fc61f0d9923162c288c394ae11ba460c10107091a4e346869302a122ee26d84aa916f136c26885c48e3b105c38e48b39342174452685908c5318a4316813e9163053c2288085115f016c030878f016d22a62b18bd084af095c4cd48a7933e18d41498594914318543c8489f8e6a1ae437c45b98b72265a44ec3651339226e0f989d303e922664cf883b111e16521c4c99d070e274c1c448978a4e15aa436c4db074d142e4d285170a1519163228c0118191fee4d0894f08dd1f0e1b285648e3f16fc08785c28ccf098c12f4665896e1f0a110c2210ccd076e1108664838b07140ed4197832e2f5a333c7fb0ccd079e3fd8d8e83cb079438f81e719951f860f28cc68f670794662421f9a9a087a30cc619132d18d631a899684db09b43d989948c6718cc4cb47cd81a221b234bc2ef027a154c34b476d8f9a2682313c0c30c4d1a564ce85290d291b0636a86c08dfb03443f0444b897e1bf21eac3d51335107e1b1809d00fe112a175c41f0ed90b261758419059113a62db84e88a5b20f4296480d9086203204ac48f01292256208835f055e13b2428c8511335131e1f084c68d9f1b3c4cd41b9811206e23f5c2b9131e1faa3a4c7490bf714842fd489392be160a446c4cb135d221e20c841b027922163aa857e9103257c13e487f897e12b243ccd4b043d21b643689a090e316bc20e831090db1a9435d85d08ffb268c47787f30b9503ce07989df01d518f631e86648f43110c4d145b98b7226623c7c04f00a607c2339cd3b06e31ff46a4837080a31424339805084270194109405180a21e3a030c05f00c607c202dc05b00c207c23cbc99504ea28a425447538e721d4a3c7c0210032114404b80b68ce7266c03180590ce501464cd806100a219ce0f887a110d90d6e670835b19c50d5e671835719c1082633982088cef362c6d087970cde360c3388677057636c43c7486f86c226723c7c51f0f1d21b62b881a304191dc64cf877107ff20441ff450b934a141450a850a8c4f189c4ca456d8ada2c243a7486b9812307a3a8c48b132907de294808703ed1c563fd87148e170e3468186591a2e18f4695870a8b5b16b44cf4627933e189c3a845ad8b5a28dc2ca4451842e1142434c5190a19219e41c883d027d1db61b382ad05ca1db2424c1b1001a0bb401c884890bb00e4188485b933e18c4427485985ce06b2238c3610a7e11c2428c25b13be0952427c99f1076223c2b2484d8662281419742f785ee265a34bc2c506be1a5a425c9950f56211a424c13d091600d2423c99510f616bc2df430f8d1e21ec18744e98daa13a2420c26d04c60a5614a899a877f369c6d48487077d20fe18a89ff062511ee25f847a88ef011402380ea812b11dc24689a3029e23e404a48318d1e117a27ec7fb1b19126e4cf83f90b4220441544073893601cc27884ff09f920be043899c90530ac40a7449b8aba266c4ca899f0f3a126c4cb463993fe0e12240c48111e6268a31bc6390c6e04fa411c68f070920860b18584901f136c26889a312be17322eac3b9140a0eda2b4c99d0712273c1c144fd933a0f8c043838482b7056c4d044c9859a0b2c251c9a30b9a29042e5407380e6267223dc6bf007613220adc5d1147a163a0a3c03b015b0b9c23d409580060542039c99f0aba266c0398631132d01ce04a84a3015a15744cd84f109fa01cc04a80ad0aaa15640a38997065226620a3c99507c600ec0a384cb01c101ce0ad80728973268415b84b882331fd42ea40738512266c08c815900e61b3c0d1869c82b71d540ad8288828f26540a3826901d5025604a80ad0aba13c427e82e70ad1203645586a882b7056c0ac806f03dd202e46888cc8ee3267c311875190f61682354c80f0d51)))) (q (q (ReplayFast.packedGroup 6 0x9d233ac2bb064e1cba118c23109d9189631283268cdf13543e045998c2e223c2cc43fb918e0fec38a45f187f619ba2f6c3fb03ce17c4393867483a3231c1fd81d08adf231c1fd85ec844715bc5ed82228f932f6c2b787c88cc70fec331460f918e183a0c9cbdb0ade23240c945618ade2f6c2b04657918e195a1c6c8c70719061e2b7818683c315bc5ed81e08abf15bc5ed855e8fc715bc40045b18ade2f6c2d847938ade2f6c3ff41d78ade2f6c0eb40e38ade038a1f7cbdb07dd19065ed864080172f6c0058be917fd07664638bdb0ade23240ec42bb87f60aea193c3fb064d1dae4638d008ed32f6c5f3476597b62f8a3b0c8c71a051d264d186c311e217120b5c3e5062105660b5815883832f6c463856f199a0702385c3fb0c761e4a345c1010c7e0dfa226c24f04a61134268834c8cef18fc3c646558512267231fc087133918de11789ae8c431814303c6070389184e4d2894f110917fe1fa888f076914e60af88fe88f30fc423c444d883610642454449981e14e21d9c6cb0f761e4211bc275145609c2119c2370466053a1a3cc01181a1f8a028c051133d0b7622689eb08910b4e0bf869c854f11442a6405180a2267211ac4fd1b3d014602882db134908264d2840f134a14fc16e418f883a0c420bac3e310b904164d088ef0b1d0146094810502ea26744d18967056e14a425f818f02c608d402888f9089a103c2c140518412268c094810502ea267425182cd0fe61fc40288582853f1a0c3d4884680a30ecc028423591de2424466418f934604a40928123020a08240ba899d031e23bc2c183b30469063e0948105133a268c4b382b70a52063c2c1424193420adc0c7423591de069c16687f30fe201420bac1291346259c25f8174845b18240d241758412041409489a3000a160c28b817509460b343f8822d02ea04142c181290eba26741d9899a845b0b9c4ce83b31336265c3ad86370d960a5413682350032006c1164235800a1144458896103e508b615b814f044a066c4a4868f06660fd422f4175820a160c4d180db01ae1a9447c899d081e268415b817480eb02741b18074841304142c1812913461d544cd855d133a11c43b5823482eb1454226412d89960382089c2b7063104162b7889d108604143aa899b11be054c4d1812912ce04b458e874f0a4226542d187ab0c422f6c104811310c2170c3b48175132e2ccc5f187d1030e22a2104c6c1132d05d60918ce31086041446f889d0eaa266c0a989a30252259c0968995199a30ac3a78521032e2f6c5f3863f17f619140cf8c01181a1f8c61b854103ca194c6a285a30f5618846db89371bc2049469a8df701b6035c1c98d951972044c3d9886119b2170c2df8cef0eca1c2c0ba8d85132e23bc4668907120a246c341412d933a225425f82b705ce00141f1829f05a6154c09e87ef0cf6136c345817f02b205740a7822500760c6a089c4e9132d041609489a312d2259c082883b1a3e227467b893702261d6c6158c01199a36dc5d28d45024a34d4685812319c62f6c5f686410e9e14840cb8be717f219140cf83ed181a308461b854103ca194c1c686591bc204a46fb89a30e922f8c3c3812d186618140e286090fc2069466c8cc319de195466a8d031b0a33ac68b88ef119a34046958909034234f465c8371043e18340f382210c1e082433b4105932a0a4c082883b0b46188458e80db045a1e74120886310c2039c2e181b90bde0a440dd84d8848313a44cb422d8ade0414421899b01b6035c4d18393024a34d40918ce3097e0a4c1738c2b133a20ec6a28ccd068e155c2ad8bdb17da19043a78521032e2f9c5fc8645033e168c15b87090ac637dc6ca8005132e2ccc2db817b0d821f444318cb9030e19345e8865317c62fd46078539186e1504120868b02fe1d7c3b0829103760a9c0d1869d08a2085c10d8215045a25240cd884d07b622321a3cbdb17da19043a78521032e2f9c5fc8645033e36dc41d856307da347c685889d19ee37dc5d28997039e1d2436083ef0bfe32e45fb86030c9a303c29c8c1f0ca630dc619838d0a82071432c87b31982243c66a8c011a0633ac68b8d011a56068469e821f04420d1a2f0c5530fde12b2120cdb702a626742948843020a1c2449b8de1113a136c3f4855300fe265c2f08d450d8232e43d98cd919de1c2c6c2843503da184c1368635048225442b84613847e21b2104c613041125ae228814f010a07d24b4c99d0252268c1f1894112cf2684477815a82570eec4ed83bc8247048c09584a2846b08d44d0478797da0fb45fa886a825b2f6c3c3856307dd0496092812d094525961f1894092c3036c06b816302c2174435289a091ef131425747878e9e08045da474b8c4623da385c89d107633dc68f8d0b0e1519566fb80db01ae268c1c98d950b06227467b8d0b1a0619546668db719aa1d2c6f08d190cb618f4334867105761e1c19386250a3e36bc6cf84fd10f234f46968d0b1a25073e2b7899716661f440e7421188a208423a7c74f0adf15bc4cb48fd97ee302447e4129824204a4251438f8a7e0e3a4abc7b319b10ece2ae847102b50b6e29f83610a320a3c50f82da80a3266c15489370eb61b840ad8153133614fc28b899f133a18dc2388361112a1594028807307ea04f404e83b292ab103c285422d844a08b43e0495382c207ba47bc79d0ae1) (ReplayFast.packedGroup 6 0x1d742a34017932e005c1ac855d1336267c31889990da60ca425989951256126c1f189410a55005e4cb80170652266200bc55d1336267c4cb8631132a08c427f808709e20f8c1c082b7070602ac15c82e70aba266c00b85550ab224ac3aa846f098a051c0ef8269067a13fc27b803901ba01cc0478059027a0194105407380e6107c09e433d86260cf407042318d9e1eec4cc4147900e01840a388a0802f287c15680170022005411843598aba267c4218845126e266431c899686a3267415a8568869f085c10c834f06a20d640a74343868623824f3c3c3057e1dca4efc6bd0ff5017602e89e686ef253c41d83768c73266c36584b289db277c4d2405f884213b2027c05f009e0ee21c1c99d0c720e0a4f3c99d00c618e4031805d070527962dc81ac87170adc1c5498b8e9e14845df89731315278e03c84629313360c4c448f5814213623c9cc010f250cb61968a0f06651bee16886d30df61e5447a46fb8da60b4437d459b80fe166a4f0c5631331242e4d2895f121515a644e83c30ad1157e311899e87df1d3c2908bbf12e608041f7860317da157c1f6860693bf14f414749dd887622824ebc7bb09bd1e5e31b8343045d11163cb8444937b1e744de4705855215fa1f4c33913ad0d261c68658847315541f4423388a20d24470422f982a305c11c8233045e0d2438249d9860621324ebc2bf0669269e69e8d2b199a269a4eac7470e9d1bee3ca86fa93a30b040a749cf8f8212dc18c49cd8a8611e2457c573021206aa450c451115e053a2ddc79d0b75186e3ce88a08b77186c2dd4149828605240a7470b9982243c66d87650c9e34ac32b86610e1507ae03c81ea93971e7430a85dc9187230c2c249c9933e223c3188564878b1e641e249c7974a1d1a4e2cdb70a3d270e4d086b911e2164a457c081115d27062dc884c835723ac47681aa8adf198c3d9856e90d72fd4435888487d3130c1f447478bf625cc3a386e084f709ec08c443b842e058421d49bf8b02296c2bf49bd8c4616ea4bdc65712f526ee60f85408e471ecc4d3456f99b21c8a1fdccd90c9e0e3466083fb19aa0f3c06a856e8b5726542d586810b7d145e3a78516937333bc32b45178bf625ca282c5170a0925ee43081d5999a152c4bd41cb83aa072a0e2cc01038926de3dd86df0d9618a4473456181a2158210fcd3b043d1b6e1b086da886326643dd8430936b1f8466c472399de1c8a4d9c48904611aa635586a9027d26b638f8150880b14641b0840493131da432b8988930f18f44c349ab8eca26220eec049091106fe0df81dc85af0d8416b4741932e268c3a4888f0b8a158437f86a48e7f1cfc3a089b08d631ac40a849a981c608024d3ccd9132733bc3b245ed99b233bc32b86590bd925e628c808703e1070e13981c28bdb33543b2896f1a5617b2430c76910c1180e5f68bf50c0625e2424cd2d1a790d565f6855f07da08b21a7c8e106aa0d3a31bcc15182e08e431b46bb8d7616723b0c87b133d192e008800f1091079632581e4833f067c0f2464d8c96193215dc19f0c99075615d81d4837f0aec0df46578ec2195a3b4c7611a311d963b08d16832f065c3b4454198721502370cbd30ec9133e26789a4894f09b425345718ae2266a2ccc599133d0b6e16d89a48c3f1b8430f48e98c6223a23e6c0d90f9913d627a899c89a71054269481385e6204a212c415084908de11b89948d9b204436645c58b8a268a14bc29713451fde2dc81a30ae505960b181648c130b344c987f6837b0b340de41a58c1206924c8c5b50ae5260e5a58b4913061c924b1c9a30b8a17344b1835c8f271e4c0d2498f810a02da400c8011b4d1c2e31e8d3d0e15263660f86069317300447e434f869e114238ac16303d915864cb80d70e2907162b081c4899f1454113850484eb265c2668275099d262632c8d2b0c7a34f44c3c8790cc736544d189a11b06110c331498587de180a304c1e107da1822218c5b7086119d66cd8daf1b56147c28386748e471d843918878831b063410f48c9814215f23b5cced0ed51d0e3a188c892fb05cc0a744ef92fa0692246cda71b520e4c247848d09dd260e002869293031bf40a8497f83ce367a2e1c41d0b8525f64a886088c1f32e4666854b0c1d25ee66a896e92f30fb460f45ed9a7a344c43c8d27044219cc2f64977986e15024bacda7090236a24b9cbd10ec9201619c880492e323840f8496f99d61daa0d5c1ab0d490d3e1a788e092db08041f7496986720b8a400c8011b5125861f78bf692a30fbc302454f8512138a193c54f064d25266618cd49237349c466cceb11931dac68947278e4e1daa463c2bf06720cca454c1a309c92236693867289c70ef41dc82bf09c5221661981c490db0fbc5fb8c0890c334ac330867d0c7a1c2e43c866909fa367c6d7851f0e1501562dc805485570b14155485d8d0e1022388c7430ed516c62d881a48cc719a427e87110cc52006246848f029d1cb639a86b90ded144e0a0872c846308c409e43e984d60fa428945718f7614dc52485708c1f183430747a5871a1e9216ec2dd1341045e0d9899902a216d408b47ff93461b0c47d85c48fe31ce42d486f48b9323e42e447a58cb218f23a1cccd1972152c3a1472f88a2082a33ac2bd0a9e19d2393cccd198633543d24233982a08cc60b4715899a1bf42da8275946615e20b5c23702d6)) (q (ReplayFast.packedGroup 6 0x194c6f0899d1a1630041c687870a821ecc66c8cef0eca13c468981d51982181c19e8604885b092c22a845b08b2115c20d841908ba245c107820704de04f4029802b119d10462c78a3f0b250eb6660841084eb167c52985a0822b267c43d896481fb03f460087551bc626943bc83f31b0626845d28199032e002c20b84230842268c6ca848b088635144cb8b33132a2c744ce8d0b0ada1f443a387c917f613dc32283470a8207946db8999176a158c0f089fd0fc2333465c854b19b233043298cef03aa10b207ec0fd132a030c060899f091216fa07ec41507e6094c127824b0c660b9c4cf85bf082e265c296865f01fa20e436340fd932e14b44d080fd022a0eb207ec997111e1654074877f0dfe268c3cd89a1027e1fd408d80fd132e223c37f89a309b626642b087410d4a1c3c4b1857681fb12bc26286bd1386164c47786a504ea16a407e86f08cbf265c48187bb133116fe20a89a5121620ec50241e183c20fb4303454789e210460ea8d1287e728341f9840f13490fee19c833f11610fce1fd863308220134024899f132e20ec447845f0d1e0fca27bcc0111f910b63b48d13071a13da208c99707f6267c41d8a0d0c66223c44c89c908be0bcc3478553004e20244ce43fb944228643bc87811a3e28341298633048610440aa80c1009226544cf899716661d3c29081970016271c5fd8645085a1d543ad8c01068e0fb43c3854103ca0fec43d854707fe0a4c2cf86cd0b4a16fa216c40f13491046506840f08210fee2198d8517da26543e88d45163a32e43d98db7081e102c6f08d9507f635142178ba51b4e1f2430286071982243c66d864f12f50fee0f688ff085a34246d38ccd07f610d64e78620886710cc21a81ec8b7f197c2df4411943226943aa8bed0c8230041f686490eba1d6c6f08d1f141a094c319899f1a8a15b4290819717f230346108db70822102c20985530916054c4ca82930a8e333465c89c70a9619343c38653139e150430287b30c0e336466087ad03aa195c3b48d2b0cc219f443c82210be206841b84a219432090c510875502c2085c0f9852913392886506840f134923960b088e4814f029c017813c9433283420884130916265c4ca89bf1331285e4ce8289070528361738a0c942b17a411b4a13810e14e218cc31907ca284a0b5c9e902d5284e18a841d07ae16fa508c9bf133114b62f3852c941b093c129887e82bb021c29c869682b305740ac41dd83da07742864a0b8da62662504c4990842122c12b4a0785720adc4d086a511461742502c6a31345280e15883168e17267468583990e1525961ff859e811725944ce404f809e022a500c163053527fe4d288a30c25230e26088c293fb16bc3b742e992260ba24f9c9990b6a1ce4130486785de12aa2b5c83b13e5099e133856a833b0fdc001819c85870b0c1e183b68d231a444d2411990ce04622b7c5410add27ee043832892870d842bf46918d22253c4a144ed9212277a206c9a50a2a103427649f98142082a3dfc7bf029d261e60088fc89e3360c696866109e2261a4fac1630ced277e4ef89a093e7257c4498a4b0b0d0ea61d4869693e30dc44f7c3991a7527b604381ed0cee14642c1498f812e263a285c9a5081e157428549eb883612aa48cc919052527a620e827093bb14fc35385f3852626922f2c53f09c515ee2f285f30af519e64d182cb0cf1275e010801909cd273e3a7833c8f6f098c3db41ef8a5207ba1dac2cb0769195600f8019113a19542ea49cb932e185c44782f68dcb04fc2db86e4831f0b9c0c7498b832e2e940cc4883933a26541f18882819f265430c80ce8e2b0b9c4e7437b86f61c520b5c16b1329075e0eb898a828f075c0a345bb8b76266a13dc0c904f526de4db89968233229408c40dd8f3203724dfc61513ad26f64de899a8a07272c4cd42d785ae269219bc9a5066e140a4a1c9a50b1229542bf436b928626920efc6df03bd017e1b5805e833b06746994893912626921dac54507690e264ce82b107860e2201fc335007e0caa4b6c6a502a21fcc25149419342228c4a786ae833712fc0cd4935897e1fa22b4c79d0ad11636483894b0b1924a64518892921b10144ce488b929624a23b1c6b903291c1638289a48ebf1fbc255451d937e269205ec2f3078902ee05d80bd0bde147414887630376135c3af458d8f62163238ac2b906f21c5423748859066174a1f9c99d056e0fca42bc99501e22772235c26d0f3a09621c8c85711160e42233c9a308d627c4233462d80fe07b20cecd35079e067226bc9970b6e18b426b47858eaa253c2c44695933a0adc34a41ef810a07ba380c9950b5e1ec42df46cf87ea159231cc79d0da61f5a2b4c6d3113d156634889a48aab22741c444ff933a0f8c01d8924822712fc08944f79a5a198431e86690ce2072c312851f1b5e367c27e887909e30e6469e42878d6a0a1a260c90d09810f1626284ac86b305f4256433d976a26645d2856312d90ca628c880682331f9408c42698d820a2c09f4265932a21ec3804017933a15744cd899f132e18c41328935002d099636787bb133108c64d182cb00e1077e3ad8264828f262c442408f8112021c14c4017932e005c0b1808f13310376136878503d9005e00b89971332023e278855d1336267c3698329052a26543c283c480e71c7c3a940599336267c3118403137a) (q (ReplayFast.packedGroup 6 0x2474492408f933202cc4d1808f021a02cc4d1808f082e0352086c4171349035607e80b313461134129824b0c66347c4ca8b1d1bc2265c599874f0a42065c00587d1138e2fec322899f133a0e646858d4513462e9447489bf0f922fb460089d7068e1d743ad854509ee18141f6811508ba15043038cb9199a03540f287b319820ccc6db85ec8217360c5fb84490c9a094432987a4816702cc4cf80c3011e030424489a501fa11346a28999132e36dc1f989a11a3e18cc085880d01a61592085cb3301c614840cb800b138e2fec32289a51bc236544cb89a10886360c65c854b067a23a45fb898717da11242a083ed199a19343d9865319b233bc32b886103aa33043038c010c09027e04f845081b70f8c4ce40d38d820aa41438292816726544cb863304a60fcc04784151332268405984170f761bf46db80d30d4a128c2a4899f0da61e7406d82d71339036e49881b481a726544cb87bb01fa0fcc6c189a104a6092c31981690cfe0e8c17b8661014214fc106806f01a61e6c2a3878913d20f94173836f092202b2069c995132e19fc17b810d1a6a1eec06d80d9133e105c6ca84431a3e034c43d852c81a72ccc0718521032e002c4e38bfb0c8a0d1c60087870a8207945f6810b182e351465c8d0b086a0eb2059c63304960fcc4d0808f133226544cb87bb0dfa10544d280b301a6077c0c285491666038c2908997132a271c0cb8bfb0c660fcc4d0808f082a26643dd86fd0166034c1a38c011b2a26941748de10496333400586451b6e110c07e8d1f1b06267c6a28455133a342c1cc8189088e0bfc2a586c5061616dc4e7829317ee15943098c0919722fb40e841898c660fcc04789990166092c17b80a106ba24ec06784e0830b17342e788ef0d8a0c2c381870f099a16dc17b835d133e0a4c4ee836b0ef222d445c86f881a702cc4d2863304960fcc0478999132a29040698549030a028449d80cf09c106164cf8911132e1eec17b84d907b21c5c3d1887d0f2224b416a40d3933229040598d950c660fcc4d0808f132a2ccc0718521032e002c4cb89c717f619143dd86fd0886105407e8d1f1b06172c47888ef0d4a042c6008347182e273c47e854103ca37844d289951b6e267c6a2878517da181430387e10e1632e443d852c819f06240c280d3084e109400a8011019d11564cf87a310fa0b544228843125a0eca059c08f133e18cc12583f3134226644ca825308aa115c23c841b08b611644cb824f040e245c34e80a111ea029c17b84af032213142b480b3000a130c11945698ad21332358c39913391a66080863f0701195604b86548c4314840cb800b17f219141a3854103ca36dc65c87b3067a188438543e187c2225a330c53f040e2322328c3611339168645789968aab15042d0453b85120ac44b4452b87e226ba1b7c169021208944e0430b821215dc352835d0a92128a183c53b10d10b860b1882114b2164a0efc8f10d860b82082c9a111461f9c0d4810502c61e32047c253049e101c4cc8633069a135426889a30ca232e41b783070616130c25d899d07e618cc121899f0aca21144d088a3011e15541bf83c1020223843e7852b03be25921b7c36f0ac91946127825307e603f41a684d118022ed44c5800b1332158c5d28199177e25cc5fd86450a9636dc68f86511332094c330899f11d2265a330c603133919465f683470c9a0fb43c385410f6619444ce8399080a15b46f0833d0c0a181c660890f1a8a07544c4465f932e1a940d589908c071b6c4d24589858a1a622b7c5490a7e1622278c2190d3909466f089870add03f607e825309e226941288361133916fe408817a834f268c3f981250246069a278c25301fa093c1a68db707e615b4268899f132e2664474885b1a8a13c4202899c8b4307841d6cccd0fc2336432787ad071a1d9469586610c7a19a469e887909fa367c6d7851f057a06fc19385071b56366c6c483711a760eb469345478f362852296c9950c721e742d789ac8a23223c4cf442d82c61bca08cc9a50a7a0cda042c7491331018609f83ff023101764ce8061010a017405b43b18672280a07ec0fd1346094c127824b0596151450e82e708f212bc25d84c308ba275c112833507560fac470822a8667333406a865281fb266407e8157085a0fcc4d084150c66267c1078421091626544cb87bb111e158437f833305b62672199c6c512be077c3fe86b0841f26943ad890a81fb168407e8bed13162fe42b689c7068e35142168db70c8219141f982531972193429680fd0ada35142168db707e6094c107863305ce267c4af856d1a8a10b46db899901fa10541f989a104a6093c0bf806b0ffa265c3dd888f09e2108424589950ac21d0437f84db02a212bc2628568841f083c27c84f0841f266431982e712be267c21680fd082a0fcc4d08253049e092c12189970f76223c1078421084613cc2458995133a158437f86a509460b343fa87f302a205b436188b707f612bc0c884c5136e1e7444f420f933e20ec4cb888f1126083c10381010a22085c05082250aee16e41d583b1066514b66f1899d1a16273c30185410f6633342a5865319b2151c4e78bed0a59151e1c68cef19821d942a345a1932e267c319888f10b627244d2883d0842108c08a87508a5b30041f6862089e30fb45f6864113162fe432289c7068e32e4326854b199a) (ReplayFast.packedGroup 6 0x122444488910b6e10c46f08ccd05a61a7c66c8219042e33bc4c182250cae0f5c43082b901461c440ef860702b61814469830d04461f7c2c640498f02268c3be81b313320fcc4d084150ef2023c4ca85a3132e22442db817b0bb6217c39d858d05f606b41ec888b00a100be00a899f133200bc15486c1132d00be00683f301b6268c121802f07e626844cf84151332036c4d18287002a030c060899709121b04073899d03be028c098402f805e265a021c99d1a160e644d5402f932a136c4d089090b5e26643b087bb0da6159c15281b3099a0224082401580020324065841501b6268c1f989a10486023c4cf8843005e1f941ff880d1212189c4ce80150ee22652017c99d19722ed44c5800b04a615b44e38bfb0c8a0d1c32688431332158c6db800118020fcc4d080db1346110c6ca8d83011e0fd407e8d1f073200bc07e8399197200344c5800b141e094c2b689c717f619141a3864d1332158c2488db71802036c1f9833f107e2e9419e803b008623f458e8b490a8223f45da804903c22cca024cd1f1972342c4d089a3088636546c18d45075900be0178d0b00920fcc4d0824300ea030c2458087091227fc24f4049932a2c744cb8b331a8a23a43e88787174a1552017c3991972262c0058bfb0c8a0d1c32688430a9630044d089a31b06347c14480131bc227fc3c385410f6635141768d0b071a196431e8663134e21e200ac07503be031408e848911a21f7a009c5010bc900364cc808f005e267c4cb889111120304026804b002a004c006841501b60fcc1fa80fd0486092c12986330f76012402787550ef21e0402985491262083410380cf00de0602029c053133e268c4d0806b09f2109421480570b7223c44ca899711de13342bc88ed04c2015400186a5020e1e2443e82d080d70834103806f0302060c067816709e605940ee405389920eec4ce83c3078e03740a782e7007d0126017804b009a012404783f5049e092c12982e7118e1e2c19784af067e0bf417c8453072a0e1a027c997018226fc4ca402f80d6029c04783f5005e029409e802b133e265c24580db07e603f4121824b065e266419f82bf023e013c27c850109e6023403780530449023619f820d072e179403688e903e5013e4d082bf0152029409e8153082a1094027808d0855013e4ca82bf137e1d543ad829308a20dac2a4845309ca0e9403681f303ea274c02740a98202253c4ce8451015222c208fc33f08a21a72035c2e700d600bc15f808f049e092c129869d139a12bc25d84c311c208cc2288215043626741fa83db07821f6c019884c81cf0a4c38240a980da07ca017c02f0a92105427c83f313421e144ce80fd13b6023c1fa82430496047c04783f5049602a4073806b09e21a7410b822505ce0cd208fc12b0786037414482e7007d037600d8217023e0842017c999005e03744cf899701b6268c1f989a10c660d744ff8755108a210c1d9435d9666038c0178c0107da2fb46f0808f1a8a0fcc4d080db1346110c6ca8d8307ea03f468f824f04a60b9c19a84af138e0c0c3c38620805f023c1fa802f091103764ce80fd011e0fd406e824304960b9c01f83bd0f320caa06ec779011e036c4d1889d01521404073851d00d2267408080dc86570f0c14488cb08a2047e03681f306fa07d2073c3f5027a00be01780e681b7036c127825305ce134425540db823e03f4165808f07ea115c48a80da823f0b9c268811f049e094c255430b807e053a182c5a30fb10bfe4d182c108e6119a176c64f199a3362100c74f04010ba64d087e711de0b5a170cbbf12e50b5e20889a085a70b4c04842d5810e07c44bc891e8523228c48541ff8a5210ea0e8c2ed02e906f64a785451346228c2b741bb8046007429d41ad932a1334182418584e60a044d74133918a2682098c3e30d15049e39c85b28243303461040638f721f144d8405380a6018c1dc411f81fa268c04783f50596151448a80da81cf00ac19540db8836221c177802b0359023e129808f134a14fc16b899c817b0b844d0408f811e02f43ad8185017a1d741f989a101fa039c4ca844d1346228c4cc89970f76023c31982430552135c2db8573021206ec2fe860103fe146c06d89a3114624b449380510379036e2b2845f026206f40908127023a04cc44140bd811e02f408f8633133e039c4ca83f31342023c4cc899701fa11344d182d501b61eec36981b50f3e0a1c17488a30486211414984d70b6e04242d081d102421fac3f68291037507460ad811d02021bbc0e882f30dc902f6319899f01ce26541f989a1011e26644cb844d1346036c3dd86d31146030406182530b2a02f446885870912243205ec997036a0fcc4d0844d1346228c12182ff05ce0fcc4d0844d1346228c06080c304a6093c05e84890a3a04040e842ff823a0ae434589450b22235c46d86eb0bad0b564cf8565023e034a08ec9a10b2627d42c740e79332023c07e83f30c66265c4df875b05aa1d743ce86d3132e1eec4d0811d0552135c07380e50ae604243ec81bb0ea61cec30081210a36182445182e91116259a16ac4e9114d09461f583c10255077e1f989a10486122c034867683a326741f989a104a6093c121808706fe0ae4156815b091619dc0b18069078a164a0c4c4890809061605f811d114d04364ce83610a320e0a06acbed07da16c2059c99d0512))))) (q (q (q (ReplayFast.packedGroup 6 0x47e371811f0465083e082855d134a267c4748998820b267c082899904ea23a44cb4105801a04144ca8263133a225429482a5010e07fc06787ef0a9a14e412f821505de0ea414083a7006e132c450828907ba0ad43e9417b89b61fa2082c99d05ce265c44a800d054a26644cf8275020a12fc06e829302a61782082cbed176a0bf409a8275043630043208645001a225415287ef1332083c68f8de107320fb46a2854b01ba158c4df875d199a36dc08282f50ee22fd465c837f18122e943268957011e08044dc89510cb22634660871119aa0cf46958d3d10f208842f8817b06e10a9e4cf884300d60aa44df420f912a003415287ef04ea00c4114820f13310a9604e83630b35083e4cf8275107600c44af8135112a188c006890b041e1d7420f87710fde0f3425f82b7054a08f4153899f1062223c4cb42a7900a066c22884e70d3a05fc2e387f50552054c2f042a58a5223944cb83fb111e20c4089425586720acc18a411793321eec369811683c3068c3dd8254806300c41f289a2806f06c401b40e5933e185c43d859e817721ec2cc4031934600c44d2886f081a2672018c997133e0b9c4cd8631134626643dd84d1081619e436985eb0bba15c43ad8031052602ec4ce8153013a1a5a018c9a309a21514165840b074a078424b80e50c6200fc1fa86cf08be1a3c11286bf0062213205dc26d0eb61d7431889a30a8a26643dd840b0ef605fc16583a509a219e444e883b052626743ee81530b6e14a434b85d9021218b403f80bb086e0e040dc868f07c61bb415241e19346266426881e10032267c4cb83f313361eec31886d30bba15c41368509054d0fce4d183e588161344173893487b3158c4b043d786760f161f583348783058c35e89a10a2a09021dec03b029d032606380c90eba16ea1a7c34f08f50b3616686e1176a08021ddc9a10fce259a1d9c98507da24fa0cec371033a34ea1d7c99716661f443f143ad974a038a163c88910ea21ca08fc2bf023d010620c82c700810e964d184d108cd0e8e1eb843f088207b20eec99f07fe07721a5c36100910d0e119834b08a108ce1a18232872f0be41a340498a7a01221cac7ab13f90e1e1008950870708742ce437f98020fb460489ba81c7038c3708bb513510df6121805486cb2e942b1851680a71904029425385a60be4322834704a5061e121818686bb33c43b2433d99e21da219bccf10cad0cbe677876885db1f84176432d8fc2336a183c7b305d90bfe3d98cda85fb262c5fc42fb93162fea005c98b0015065e0cb8bf885f3065c5fd42d3832e002a168c7c917ed0b363a785fa85231d3c29040e381c617ea069c84301a5082646189a081bb1b6406e4107820e22ca0ebc6290dc907160eb81c483bf077c4cd40579076015a09ac13504110a3e49489a48027007c00940438c56010a143c291134909ee41d865484eb25544d2426189da2682079c56b1349032e0798994817f02fc0654223925e26920fbc5b9034615ca062c0c5132906ee15f81ba833f067c4cc40538c8a014a0cfc99f1666038c4cb88e9185614840cb8ba50e8e07dc0cf897704460cf2129c977033d014e029819e849f30041f686488487038c290422397f62fdc224421b98020fb40904211974a06640cb8c0104220fb43268c21181a2fec02a42119802002c1f68648840f065c0fbc00b17f619120f9c35f0b1107864d1840b05fd077e36f853683bb267c43d862304e906ce50d81750aa5062e36283ae830705a440040078f6a001a0bac2b702e906064cb8631133d0206010801904c61144040854c8197032c151827a82f7347c0d04167807a1bca051c0a3134905860b0845103ed0596685899d0c3a27ba0adc783093504ee4d0894f114625040a88a4d0f9904e64ca85af0e3d04de10c83c7131d04d600b8470823f0d1419a411d8aba1d7a024c5190092005c20b850c82331dac666860c821726741f18694800f04ec09c8137026a1cdc3ca8006820f268435a815b0fca04fa082c055174a0662074c995010e0f8c13187d481cf105c2ae80a481cb268c0b98475031503763ad87bb0c35036e4d188870ef5033e04384a4818b1a1425440a98a92257c19b40a78c66003423e40a586c20c1a051c4170231023e666854b0ca502361a2834280e716d42d9406b9022187a02bc36507760f1c4ce405593322ed42b182e080a70d1c4bb404f80e61bd2026c0e501d21bda024c4dd143e0a3a021c8450af5004e00c802111610036129800d0026180c4ce4013980200341298db707e603f468f80db132e267c6a2899d0e9e14840cb800b133223a45f689c7080a0fb45fc83470f0e3784324854103ca10d4009402f939e1812009cd0b199a1f841768cd9071a1eb40094015859a0cb2009cd830085003600682db133900364cf8243049600344ce8999002623a44cb4013842e1a74036889a801b2674009802f067e00540068a0f0922266441f803b132a26fc4cb401381fa0e642b68521032e002c017854b1972036c1f9808f07ea347c12982890026342c6db89c717f60cf43228d45199a042a00ac02f197230042b68521032e002c3aa83ed0c922fb45fc8c0d1842193400a82a902a60fcc4d0800d09b61e04173877d0a96105406d89a3088636546c180fd1a3e023c12584911b6e271c4cc81b30f0e15043d982ed009203046a289971666) (ReplayFast.packedGroup 6 0x33041968d151b6e0cf20cec99d021e268425f8895054a1fbc20340279972330419683db132a1e7461589a104da131c2a587d11a8a14a46c28bed163a04d459987930a6225bc0ce80270d2e01fc25281f1042a09d424383bf030a077213acdb7092d077626a89cc833b0e6c0d88124825330040ce4125854a1a5a091c7ff037204940948122837305442668169044a0c62097c26d06d104562fa82f6821f043c0db89a0821f043c13a89a0821f26744d0810f081e1012087c99513320f246ca89a305222fb40cb84ef068e30a44bb8053132a26744cd855f1b0a26845fa89990da61e742ee87bd18020fb4604893f05da3514064840300fa32e427c854b05ce0adc25f8cc1065a083c1c3822d0a6225bc082860f1a2a36dc25e8095021e060a03ec99f132a1e7408a8299108e21ec09c81dd025e06e403e83a10bdd13e61488bed032e13bc1a38c2912ee014c5fa899b133226544ce855f0da61e746008c0907da24fc17689a3070e08b4661832d041e35146ca8d85134232e42a582e7056e12fc141853102c625bc27581051b6e183c68a84bd07261234087c33f0062043c18c41838306025227bc3ed18022fb41c3822c838327cc0e087f08247268c3f981230b910e1e5da83871331067658e8995132e2ccc0ce43af963a0ebc4ca44ed8a9626e2273cd851342365443c8235044219b422381bf087e147c3a68d890d6219ca217c3ed13750e1e5d28563070d107e31184de8823107c6894305860a04fa1b8c1af13d50d6e1ad841106e2061427341ef90f2361432d867303b60af204acda7012a10bc10c81ee86d32394458436786ce0da43f741c1834611aa0cec7d10381039e6d78443033901266db80e71b12012423889a31b2a11cc221867488f3079c23c440b8ac6102a239c4670cda110c6cb40e79b1211c4073844308ce13b2073c9a31b2e039c3368d9b088e36c423942378cfe08da279c2cf0f410cf66608d851a3e0cf421483991a4e18f443c8673057b36144d08d8908e21d3428f843f057a072a278c81f140112f61cc84bc89df0a4402a44ed888e36bc239c4730395138617d834689bb366c0e58db108e5120e68f83990905136615a8744898310fc0e5449799820cf421484748907196424b43df888e130219dc48b006d0c6e19d83df063506766cb89a31b5e36c46d38da90e66366c241819c892f18f424b447b8732196c42481db08f511e62238478898311cc0e544bd8cb6212423a44ab9a4e152c466449d974a038a24bc72108f5124621f81be857b0af423ec66d08ce0b3c6ca445d9b12117223dc66910f2111c11a8479839636bc23944758c7a21e43348235088e36bc0df84738a3e10fa0f3c1e70cd511c60f38da088cf13f4335445d89fa368222ccd2b0cb911566958d3e85a70b4c32444538c821922227c2d30c89002e0058644889b190432244479bc219c2220cde10c7510fe6f086248687378c33841619bc6189202ec01b02c1016e3c7805b00b9082625f8208811b02341a143e78e96266a064c0c913350b962ab83e6806f0bc401b40418082268a021c759008507ce17281f2887705f436b42d1859a0b4214bc415052d01de03b813c830f061c4b94437871a196a1fec3fd102910d64cb888f11cd10c626084b087cf12f4291826787ce099a127c00b049d10ae15689b28853347c33e81051a550cf668f865d0cb234ac1cc8d09022d0416082833c884f025c1e385d4884b22744a1441f99860752208c02300420d4a1b8c01900360d4a0d0c1a106e11036297850c851b0a34367440b930a05921fcc87b133d046608c8d1287e71d544d242f598020bd21bbc75506ed0f764b0837e87b325bc19e4315936a0c5208bccc1022d0bd64b082f481f725844c240f981f603e208bc32d022d0f362a5872281f303e41384327864e36dc28343a9933a0adc28a8380874f034406c80df02750e2e615800d18510d76294838a86a32ed44cc837d0fc60f621a7cc0107da13ba0cec19d1b110c562a5899285ff0fb443542f5981205961f6893e805b05941b8402982fa06c44cc8029052a265a014c1b1005a00a44ce844f13350ace66082fe854f267c30b884e84bf268445285d084bb330c298425984de0d3a0f5c3631279024e04981ea84ab1a844d24233933609744fb82588343347c0d0420f820a0cda0b5c9bf1331056e2b189a912a1047e10b8952822f0d74082cccd19a900d64cf8631113100964ce8025132d00c625f8113107e1a3c2e140258062041424e84cb141e124c012899f0c6222542ae89a5048a27dc2ab855b001a045c15b800d0ef21d5420f813d0a52057c0ac85391426004c44d82250112265410a88e102d603841f58034822f045c4cc86310dba284c4df8994822f0a9434b403587b62172018c025020a27dc006867b054a154a012c105023e0bc4107800d006e091429488e51162009401883fb109900c608f8995020a27dc00682f1041e14a401b824511ca22c40128035083a00144cf86310062136c24981171332041408f8995133e15744d2887b054e056c4df4117900a1a3c3ce871f022d00964ca82f102a600944cc8233133e18c4082855d134a21ec1fc82a9137d08ce25f8254823f0414107800d05e200dc122852911ca22c415a82bf133e18c42ab855b019e0d44043854d042a192c01287190d9e047c26583dd0e89)) (q (ReplayFast.packedGroup 6 0x113c15d8653071a360c4d08d45133a365c600839712ee255c4c98ba5039e09d43888d1301ce187430781a51769049e2da8126830f1a0c4e540dd932a265c4cc83c9134626644cb81d5134a26744cf83e5134209941f68c01163a0a445f68197024201f46a28db70a961eec4ca86150fa22ccc1cc8d0b1a3e365c2b180dd09be061c666875d17ea01ac1bf8cb903ca023c4ab838d1326196411b81b712661c4403f8ba5039d099647489a483ab268c0ea89a107ca266a0eacd451b6e2c7414884ef05f22ccc4ca89970fa20d44224844f185625dc0f28bb5075e26741cc8d0b1332347c6cb81d51336268c1f28d83132a265c4cf86171a8a36dc58e829109de0be459987d106a211242278c2b12ee07945da83af133a0e646858d1f1b2e023c1c6865904ea091411b8483036e369c6d487331266240438884cd109507565f6826505da09141c682370cb206dc4f08933069e330c0ea427585ea2782132cbed081509166668314847f26944518880846f347c1cc8720821f2694087858683df0e6410f41b790f206dc11084f31b0607ba107c54509a20b2c01f854e83df3624238847908e6110c2238d9709b907762ff87c2821f29642c040e7821e047c31e8879046a19b407383de824f1a041a0812683730b2c01f41b790f208844bf8478834327944d1418380a209f2062c2651342253c4ca86af018a060c07240c59112224413283a7132a21ec4d0894f05d21abc266819d008603143d387af0b4a0c3445981a105ad05e62a282f105de05e406d41239a16048a0cec19d132906863f2871a817702ec4cf419d8bd208da0c6cd1f073206320c1c99510f6010c33f83ff018a1adc40e88190ff505ee22189a082bf047c43c41398a1e1032094c4f31b05048e30e89f0823f0e64424410f8732196a082c997111e1bfa042c4db010903864ca8617053e26c2066c74308f5009e4ce802705b500c660083ed070e2632013c995132e26641e489a1004e009461540279a8a03344ce83991a3e00c42a58d0b199a32e41488bed032e13bc1a3897712ae264c39080270aba26642b1807d0c9a194c1c68bf5176a36dc0f78d271a261c441d98ba5040103364d0899d0a52009c4cf8995132e185c018888f113220ec1798831019a30ac12288e507f6044a066c995133e265c30b883b111e20c444c82f31a8a26642b180310a96342c6668cb905222fb40cb84ef068e25dc4ab899300fa1934329838d1342267415b8bf5004e2ed46c289951b6e0f9425f855d0226066c0c789a31b2a0d040668bed07662e9410040cd8e22344c23d848d012b1a0439c807280fb065c227403180620b6c4ce406b933e1dc403582928063266401889951336267c31183c90da6100c1f380c90f7a01f2018c027006215744d24031933a009c4ca899705222fb40cb84ef068e26844cf8617109e0094615897700a6023c1cc8d1f199a0fb46db8d45002e36145fa8c01181224fc4da84ed0cb218f41c3822d19861c9c214887903420af2013c9a1036e043c4d0850b133e2fb42778bf5176a26644ca83ed132e185c04a807f004e213c5f68291032e13bc1a38999133a043c2b18bf5176a26840188095130a10bc22781e507da01fc1768ccd136a13b40128db7081e351468f83990cb2033466187270852139c3958d26819b30ac27b407f8ac626144c68c0112a1009e4ca899d132e009c4cf888f1076268417386170a5201fc136801311ca0894418811280ff043c4d0807f004a30aa03fc995134226744d18997133e185c0188a1b05ce01fc58e829117da065c2778347089e32e432689990ac62fd45da8095130a10bc1838cc1065a083c6db840f0fa235146ca8d85019a041425e8d15174a183c1aa8b32804f0a445f6819709de0d1c2278cb90c9a26644ca899d021e158c5fa8bb5134200c42098095130a10bc18382b705ce286c207899f132e185c6a28d95134636140128c2b07663304196820f1b6e033424b818300fe066c19f8ba5004e20fa066ccb91982152c4b784f70a6102565d2820080ff0adc6d38da9012a123c47c88fb019a06e2018c995133e265c4cc899d021e158c6ca89a313422fb42778bf50522065c1a38bb5006200946158ccd174a014c4bb8201011e0ecc4da84ed01c220ec05d82f3023e2674087826d00fd047e4cb8995006233345f684ef17ea26644ce810f0ac626844cf802518562ed44d18ba504020ecc2d78d950522065c1a3897700a6023c4da84ed01c220ec05d84f10505038666689b513422e946db8d1f026a0e6432c811f04da0b9c03fc9a1112a14a425f8283098e21fc3f4815f03621fbc26a84cb03d601fc0f8821511c203841ed835c823f0e6410089950b5e267c43d86171a8a26842948d8517da16ac4238139053a1a1c1c98089026e11d408f83530e420cbc1a787268063267408789a10a520b9c25f828302be00c41368013098e12e41ed887f0fd206c426a84cb11c2153403f8696806326844ce828302c60adc25f82dd0a5211144cc810f13460b9c0bd899506b22e944cf89970c2e13ac0ce812912be048c11487e9047e1354265801307f6131c25c803107b602244b84129963a0a445f6819709de0d1c2278cb90c9a26644ca899d0ac62fd45da8201130a10bc183838b07663304196820f0a96265c3e883ed1a8a268409a8b330f2614c44b781291972) (q (ReplayFast.packedGroup 6 0x17fc1db8ccd02521f0c05b862b080104a665c8d0b0251061e4d184d1059201d433c813c81df26744d184d1059201d407780c30916221c33c40ef80ea268c16581b71332265c4cf883b07ca26844a780ef082a125444382650b06054c4ae88550276074415c89df120a241c0c380e881df268c2a2807505920b2c4cf888f036e20ec4fb89a10d7a134417383e3133210c433c8071059e04f401c80370762053c04b80ef0f56185c14d864708bd03be07786e7047608aa0d5c9050e761bda0bbc07505921fba09dc1b7133e266412a8757037a02da039c1530d7a253c14580c700e60a4c0e8875911be09e415c88d504bd01ce14582930a39010e13087e5104a253c35e8043077609840bb88b302761d4c41581ab00e50c462628310865f17dc03041b7934a15744ce8519071d01fe4d289a1081e01fa0adcba502b50596600832f02c901ee1b6807a80ff26942ae89a1036e01fa168c2bb05a2110c6cb8730867720ac3b7430b9a12045c39e82d79a1212ac22a41d593520c620bfc635109e265a063c9a50d7a242414586c1134a228c4a782930a3a160c3ac88df0d521f9440540af815e0c2a05bc9a10d7a253c4d184d11332031c0ab86d1115a1d5c2cb810711c615fc0bf8419110e09ec05b84628253347c4ab83990e7a07542a58128816f0cec240408381060f4c05b425185960942134c9a31b2a110c16b414384ba04640bc814282f7268c26884648087010c134415f89a2219a0a1c15f02f502de0a180b684fb347c1ec827d02f621e411b84551a12246a19bcd1f0732223205dc99f01760b7c1ff432f86fa2ed44cc8ba50ac626a443642d390f205ee31e817a859f26944a7884f0c5e18ac348875708010af61eb8714847f26944a7823e84ab26944a786bd0d82242414982550801081e36188f10e6a1aea0e2c1a30ac106fe0bc863d119a057c0bd40f9932e265434080250bce17dc07c419d881e21fa024c995132e1f4458e8b33038a046460085b0804b35140128d85133206fc4ce83991a3e158c5998995132e127414882f9176a0ebc06e8207185625dc0f2808f1a160d2431e80490792267c30b80270f5626842a58ccd00fa0bd44da8315046e21e41f28d95025208d439e847d19720a6443d819d0b560af20dfc049134a265c012802711d2267a0c9c7ef04ad00960c98049134a26741cc8997132a1f445998b1d0522127417c8ba501ce073c03e8443040e152c6668d1f13322ed42b183c9031626fc3aa875d18020f741f780d5004a07940478d4500d626d417889490c1e360c31e83d900ba08dc693818d0ce611740df4193933a064c4ca89970fa22ccc58e8291093a0be45d280e7040e30ac4bb81e5011e33344cc8563176a051c4da82f11336152c0248c01034a25241f28d951a1635140944193932a265c3e88b33163a0a4424e82f9174a039c1038c2b12ee07940478ccd1332158c5da8147136a26741788d0b18020fb40c9417b846a119c0bd41298732347c1ec823710f20884466812884ab1d6412a419387322ed44ca89970fa22ccc03e89a10886360c2a580491a3e2c745d281a5053e264c11b81db0326349c0c684670532072c21f82bb08ba35143394193974a2ed44cc8995132e1f445998b1d0232233465c8193072a2fb215ec39305a6072a062c45d018904a66938673025106fe0f3817b85760af426040c5837e03146ca82cf02f504a64bf866d053204a40e542d3857610fa004c95b001103160f380c4837f25fc3368299037e04a621f82bb05a204a439840c585320aec24840498092005c16d899c809301242078405133901264ca899700920f244cc4049852226544cb8b33093a0be41a382d307da30040628bed0e0e26ec0f2899f0c2e01f44d08d831a3e2664017854b131a0bb44ce82db06c20e646a28d0b0692091431e823710f201243398d27119a33344a4873d045a32e461583f901a61eec24d841e818b0a444ca89971666127417c8347133e185c1f682d31802360c4d08d1f00fa26645da8563075e0f7443681e5133a0b6c1b0839911d2228c615893f05da342c1a48ccd0a960c546a282370c7a21e402486731a4e233439e8cb91212031217dc235057509c64ca85a904e104a60948d8480170bec005432d875a0bea138c68104e10c6607d816485e3347c1cc854b04e907be30e811f03dd02562d4809485a730041f682d2824f1a04093831885d3265c33f81148233097408c407d934601f41a5899c82f30e640bc40f981f215d216ec7530ec6054216bc879044219a414e81cb046a0aec0b04193838a1e4c6618192824f16a409342d19b62271215ecdaf08810aee6d789c4853f330c196429d9b6e0d0a14ccdb7088d0a0e6db853284fb26e422c4275937219620eac3370cb105e619b865a81cf0b4422440dd92c2112202ec96f1a29008e011805c819b05e44d1408589a2021203fc9a110fe00a4267407d933203744ca80e7133e188c4cb87bb0ac2075401381050eee342c58e829117da065c10d807d134a213c65c864d166612745fa837f060e0e344ce83ed1a8a365c4d18db7199a152c4ab8993174a0f240e783e500fe360c0664265934a251c4ac858283ab267c4d280e7132e23a44cc41b7835e21fa073c99b13460f946db89990ac6342c666854b1856265406e89a5132e0a9c65c8b1d05222ccc3e8849d05f2) (ReplayFast.packedGroup 6 0xe120d6c3eb0a5501de24581eb00ed06960e2825a833f2fb41a7829e833b04144c0417787b2268c6ca8443037d05d62d381d682d71a943a981510d860e0a0b2c1c11331012602f8563174a2fb41f6804882bf1444012415b80fa009c35280dd116e200c44f40618d82018208cc3ed17da30ac4bb8b3302320c520acc6350c6208ca0a3cd1f046e0e641a482d280df13444f5406d80de01b444d414380fa0b9c114413b910e057a08cc3ad10d503e613682630b7903d6022804701e9039e65c854b0422194a06bc797068a08ba05dc0e313322ed42b181d4815326741f182b107121a2c21240a3919a0cda013c05f004d01fe043826b0a4e07c2033c02500fa017c01386a509461fd436589950f3a049a02fc99f132a017c30b899680bf267c09d899b0176267428c855d05ce00944cb888f00ce00944ca8999132e223c174899d0276266c05d855d05ce01f402f8025132e223c4ca87ab133202ec09d899b0aba0b9c03e80d101ae1f5c2b080f90b5205f436a87b90f8a1c3438986ab035a0f4437485c480bf01fc20784bf00be0f9445180a880ff26544cc8997176a04ec3e88b330ac62e946158b1d00fe30040d2407f804a26544cc8997111e0ba403e86a5027630ac5d287d1163a0a441b282f91666039c4bb83951972342c2b1899d176a051c08b82b31b06113c0f28307133602ec1e087ab0aba0b9c08c825d023e05e46a280a312be228c4a7828b11320b7c22585d102361c2438e812680cf268403f8241081e12fc0ce883b03d206c441880670751028e0518268827704ec4cf40ef93262334077413b933a02ec09d801705b504ee4ce80bb080a02ec012807d081e26841bb82da824f009403e899501ba128c39a87f5060902a6173802500fa12d4054808501b9017e207819d06ce017a06ec02512da01f205dc9a5132a265c05d875502d502ee0128997133a266c4cf888f132a185c61582911666127417c807d13322ed417483af02760f946ca812701a21ca41c982f501ba342c4bb8b1d132a1f4424e8291134a009412982ed048a30043948d45107601f45d2828b034a02ec14f8cb90286361411f8767040d049e4a684bf13360f946ca8025132a265c30b888f05d2269441d899d05ce01f45d287ab0516158c05d8cb9024e0e4c0a881591b0a342c58e8995132e1f445998c2b028e0a4424e82f901ce25dc159844f03ca0bb46a28245028630040d2415980fa00944d2895f047e228c4a78050827700944d2883b00fa257c4d088a3044503be0bc811f01dd04e6021899b02721d5416d899c8273010c4cd89970c6226643dd83d48253333418a411d8a9609d2089cbb502b62662033c1c900ce089a063c237018d03be31e88790cd208d414e80ee81e725fc15d8731050636ac19381ca81df0aec0b081ca818f347c18540b7933e267416d804313362664474899680bf14144d24057933a342c46681ee8087010c0db899f133223a44cb4043818e02dc4cb81b71342253c02b899d078215741f1836100ea03cc42880ef04e60a0410482b900be010c1318423133612545044043934206dc4a788a307c603bc22588ed11d60f0410482b90976130c262855d05ce267c4cc811d117604e4004866f135e010c18b816f007a09fc14d40f3836206bc21587ee81df06dc4d088a30aba0b9c4cf8999095e12b426d8489001200e43258043064a0c4a063c057026a267205bc99d00ae157417389a305d60f4403a87ee80e7268c23483a502e6274202bc0570116268202bc0b7174a26746158b3302ca01cc6ca8057132e267c4cc80c700ea06dc0cf8bb5033226642b182e109c225dc17682e70a9632e40d98d8301dd015e0398d95133a02dc6158bb5174a06644cc856305c213844bb89971666059402b81b7033e0bb445182e70a96267c03a81f30fde21fc45d8d830012010c65c80ee80e7267405b8c2b176a2e940cc89990ac60b842708977132e2ccc0b28057036e228c4a7828b05ce267c268837100e6106403a8177027a1f1c0a9844b052623542c1407389a205dc1a64057836e067c17688a3129e0b9c2a583e3133e26644fb80c701e632e403a8057036e267c03a8999018e0f94089849500e6221a089c1b71146267c2a282cb09a21af44a782e707c61fa4104844b0572235447985250b0606ec236827b12f9015e6ca80ef1b060adc25f81750336044c34b88050aa619ec190831d02b2053c04b8057127215242c140ef9146267c07982b30886351413e8ccd0e7902de4d184d105ce02dc4ce80ef02ee23da077c1290f5626640db89a309a20b9c05b837101de1064245841507ca268435e899d07c6277c14d82b910e2126413182568253268c07784d105ce02dc1b884190916267403a80e9027903be05b89a309a226740bb834c816f30ac5da8ba5033226642b182e109c225dc4d183e51b0626846cb82e70a9626741f181b7033e351407782cb059201d42a289971666059417680b7082a125420d88870916054c01c864b006e04ec65c831305660c8c66689390e7a025c4ba827c816f06dc0cf8c2b176a2e940cc89990ac60b842708977133a268c0778b3302ca0bb44cb854500ea0b2c4fb83e513421af44a784d11b2e0b9c1f18d45133e1fa4218818700e20e942308153018600e401b8289016e1af41738097040612040a782330b0a0ec4136833a816f)))) (q (q (ReplayFast.packedGroup 6 0x3560c48586818b0624009405783120fca024c18900be2fb40d9844d043609a41f689bb03ca32e41838d0b133a04bc6c18b1d0062045c117854b176a012408f81db174a30044ca87d103922ccc06a825d00fa183c02b80c51a8a048a097c12f05ce00940c7899501ca207c11083e5097e066c0c4807d004e014c01289950d721cd43a4843b0329066e0c4812f004a01f40c7899501ca205c04a899f0c2e009c13b805307ca037412f418f804a223c4cf412f831226740138025132a267c0e08617111e063c45e88bf106204ba0c7c189004a01f401381b7133d04be173805f0a520adc25f819b031e2014097829a84d3017c5f68ba5059a300438341898312267206bc0d7078a18da0fbcbed18020fb40fb4261985608aa129cccd04a5096e2d7829b035209b412d89970346223c0ce425f932e223c174425587d60524204425399720f32125c45d08e60b44001411f823e2672057c0af066905ae06f86b902d5090600d8033022900fe1fa82cb007d08363fb820c847f045c21b423d9a3e08dc16b423b822608b211cc08707c603da11acd8310f206fe0ed8d95134626846c18443037d08be685899d073210da100cba5040108ae60082fe83ef1c1c0fb41c784c6078a011c087042e201c01187cf038d07de4c681c912a1061e0f781f681f7265403a89a301d2221c0c34031974a066402a89990ac62ed410080fb006108a60e0889d0216009208ac2e7022906fe33482fb000503be4c980ef037d067e1ab835a8007000c0cf82988447088c4f689a4835f06bc4cd40dd81ba009a110c55d063e2692055c63f015505fe0bf89a483d3266c0f489a483cf105c35189a483c7010c29c41df808615c20e5c0430949020602180808377010c3db40bb974a02ea001c0030395010e021805e816f02dc02f41b380be2fb4148819682c301f42218026800710fc001816081df000c0774009801226920cfc0030539062e15389a48313000c16d4035806a269205fc0bf134902f605e89a48303281c4d24179911626920afc6771349056e42d89a4828722644d24139901a269209ac80f134904b63b689a4824f1fe44d2410d86022692079c2a31349032642189a4817322ac4d240a5908a269204cc95d1349019e49189a480b31d744d240539146269200bc94b134900564a789a480271d6c4d24003933a000c614899f01322fb40098b1d0522065c05289a31336049c4cc834712ee014c5da80251076257c2a5899507da351445184431b2a2e9431c86d30ac6062c1e489bd019204b4100806700b20d3c6008b3512560144176819f01b232e4307825d199a13ec1fb805d07b205e408f81d910f219cc11081e701e604d46c140139332000c4cd86d3132e14fc00b899f0132000c4cd80a51346049c451818103be04e429b8841125624c43ae810d105e26742b280b90d9e1dc428c836100260b544f3868f1046078c403845106f60ef423b882d01d616fc01980150d51043608685191339043608680871339043617380031336267c05289a3030214dc49580991082005c09388a3100e07c410c8225133a04341b083e309fe0e0441f84c506f5005e00b840f080a267209cc9370a6d04b64ea8bb518520c6410041279342103c00b8405133904464d180271146265431c875d00cd01ee5d280e317da2ed44d480fb131a300408940038006265a02dcba5176a2c7460085b0800726744cc805b004e0444012807b0a7e02944d188a3133e223c4af89950c2e005c0c4802b05d2000c0b6821701ba1584340860b0142272a001c88f0c2e0ba44d1800305ce1fcc42982f7099a1a1c04281370229000e25188ef11e223cc352819d0376000c4544115844a2132088c99900f614fc05289a300b6009c451899f004a223c4af883b132a185c00b800905d20444174804b02aa268c451895f01a2037c361874911e2136c2e587f50e121ae416e816b1006091c106411181ba158434087b91396214c25186e908bd01ee03d82a5133901ee02d8017014a268c01388a3004a257c0888999133e009444789950c2e009c4d184210fde0ba415081e10ac2037435286c30e92172c0ad871700f50446202899c80f7214c2bb405b802e04442108423091601ec3f7819300b6199a088c99d002e101203dc0c100f5029600b8417014a267205cc99f133618c424d84b2813304e402f4089932e223c08a405b847a092412581a301120b9c4ce8519047a092c021823913f60f8c043897901320d840d98a1700b613fc19f80f70066213405c812c8113265403e802500be009c4cb815f133e18c408281110112267c00b8631132a0b9c1508271024e1b4c4cc4127804e01f43528995002e0a84012895f0286186c3ad875d07a2049c4cc4111933e265c318883b08be267441882a70a320ca40f6822b02c60b9c4ce899f002e000c19f82a104520444187841d141610b2115c6510702016c4144229940e24ac50841af846621440d7848a844f130c1f04211855226920c9c99b04c6064a103c617132d080e31a86310c2e03a44cd41df8eb6077a0dcc4d1037107be07b868701d907a63dd8285123106de0db89a483ab006400f80211141011e1738524808b011402380f68393158c4cc40ab918202ac34c4009922600220bfc99f02fd07164a389a4838320ec4d241bd89b226720dbc83b051d06ce4ce851906c2) (ReplayFast.packedGroup 6 0x7bc0a5800d00b500fe01f8572809b00341e4400780060b9c1f180050762015c04389990da621043dd86310092268400489f3009a006402380ad0572131425d84c300ba04040c7801702be07c405e821d0d4a23ac3448007061a05bc44488e109aa0dba02ec003098612ec26282b9067e00644cc86d30092268402983e300ae210404384a504fe08241bd81630f9e09540f6821511c20dcc0d684d50a860ee40fd82410aa2016e2fc8294809b000c1f1896b029e22840b1816902020604188812c800b000c2a5824f00ae2fb417e821b07da30045d2819900aa1c1c4dd81e519720c1c02489a1007633344ab8b330226263439e83d90026016c00184d100ae0fb45da8bed05fa086c6008ba50332015438389bb13321b4c420803b1666044c4c68039007a0b9c1f18087094a1eec31880491b0626840268021000a0ac419c82c1100a1efc250847f0322131426181090ea61bdc3e782150359013600184d1197233344ab824f00ae2fb417e821b03ca0c1c2a5873d00260f64173872512d6053c0b1804d0ef20a6c26287e9083201a403b405b93460174158805b026206da02dc23700b5017600189990da6268c02489a100ae2104450810104fe08dc6a2823480b7351411a404d879e33342a58cb90f761b4c2b18ba507da30045f68c29009a140c3078b1f00ba047c0ec81db043e092c6a28672809f1344165847e809b158c5f68c2904020d3a024c08b000500b61658545078e109c04b81dc805715141b1809d05861cba013c18d066e092a012c00300a602a2009c3d9045d000e4cb899900060f244ca400380be2fb40d9844d043609a41f689bb03ca2654012818b19720c1c6a2812f1b06342c00986d3185624fc122822f0c7a017c13483ed197224fc2a58bed18020584666873d119a047c43c846700060aec22e802d0c1e08b41c34013804e009403e80530056267c0cd826500122654447861708be21dc13f8017133a062c2a5805f17da06cc226821b04d20fb44dd81e519720c1c6a285570ab604bc6c18d0b05ce0624009826d0f3a1ea45148c2b13621ba449f817103560acc0b1889b199a238439e817709a213241eb4013804e00944ca818b163a0d945d2854b0026017c5f681b3089a086c13483ed1376079465c83071a8a04bc6c18d0b03921f440b087d707ee2ccc0e781f7048a08fc31e8ccd0e7a233408f887908ce000c15d845d005a183c02d401381a201f406c8027133a00ac012899f04fe26540c5888f0336185c0b58053010a152c666801704ca002422f88770e7e16b40c480d5197235144fb812f1b06342c173804908620134009845b08ae27e2009c36500be06cc10d826907da26ec4ab8bed089a0794183807d004a062401381770026098439e404d933e2654012888f0c2e066c22f8877004e01f4029826504fe005c0c5812f0b5a002439f8049120a05e44e54049804e1ae406f807d00a6270c026811b0fd60ff4409402b825e01f40138053004a265402485af121200ac4e1872d0796206c36a80f3133e223c490402b809e009403e8049025e037407e809500c6009c48489950b5e014c4cf888f10f61b0412d86b500c20cbc044807d004a009c173812f009203744cf80fd012a014c4ca804f1212096c35a806102aa06243f988ef034e04d43e389eb02761324181802b0661022626687cb01fd013e03e8049025e02540138909132a014c0be899f0112013c0d487b10dd601244ca812f004a01f406e80630b5e009c484817d0e5a267c43d8009048e03f404a8053032a1ad40708027121226542d7802500fa23ac48885d31066205c4128827099a054427480bf05b212a2070c06101fe0eec1c8818f01c102260248995004a018c2d78027121205f4396899f012a13340a8808881ff265426681510bc6170206ec095004e012448489950b5e04bc03e8053004a03740be872d133e223c004804f0f6211ac0d181050cbe06741dd81a90722063c37580e11222221206ec2e70092018c0128027132a16bc484839b05361ae435a81e1012a01f40298189133e097c03080dd086a13443e385b913b1013e4ca887b00fa002401389090b5e014c3ec8847009e1cec0bc83ba812b265430b899e80c7009c484802500fa265404a8817104a02fc03186190c221c240b2406380fa265404a8817004a209405f84e9106e20d441387390d02009c31c89090b5e014c0c480ff0e0212a40d2817d13e6065403186b50206063c0798122834b09b40128995034906260c482768223062411440138312004c08889a4836f06240db427f831206da0a3c189028d05de0c4817682ff06240bf41e9831207a2004c189001109960c48264830706240c1410f8312043a035c18900d626920c5c189031500d60c48034817f062405f40bd831202f213ec189051d09ee0c48286830306240c040d38312034c4d24279831227fa111c189044505e60c4817884eb06241b542718312224a135c1890a39057e0c4815e82b706240ad41438312050a09cc189027104d60c48134825b062409641278312049a086c189021908860c484d3134908460c48558838b06242f940f3831203ca0e0c189042103260c480c88173062405c419b83120702052c189014902660c4809880cf06240334059831201620c7c1890389014e0c48052802f062400b401583120052091c1890b15)) (q (ReplayFast.packedGroup 6 0x246a28399089a07940478c01105e006c1f68d1f069200744a4822d022500760018d830c7a098c02180cf046e21e411a824b033e028a00dc00304c6010c219800b0fd1005e001803b0036006440f84c50159005600182f30572206c292401380060f8c402809e8013155c004400d84ce000a005c00304c6010c21e843903d90026001899d04c6089a003c10b000500166c1899b1a8a347c1cc8ccd01ce0d2431e82e700862fb461583470e0e25dc129823710f208d412584d10596221c03783370fd2156c2ab87430976035c49f4001800201244d08999133a265c31887bb000a00244d18053001600244d18997000e01244d080d31331002e13c800301f2021c34d88068013265c003815b000600144ce8173003626644cb87bb0c62001c0008009010e03e424f802b0016000c4ce80050012085c00089970c6226643dd80f9010e1514165817309a2001c02489a103ea034c4f1400b85de1b3c001899d000a002410b8001132e18c44cc87bb01f2021c2a282cb02e6134400d80491342279419a800b113a07a409581cb03860cac03f824d0502092405887c6801705cc268810f0016236446e80908017000c043807108c608840494009800a15141658997000201244d08999008600540f4826b03ce01c2002c0050da62662002cb33075a002c1968999132e18c40ef8bed068e0fb46008707137607940478ccd0012001459983ad00160cb44cc89970c62077c5f6834707da300438389bb03ca023c000804913420074010800d12ea351400983ed16660eb41968bed068e1c1c4dd8ccd1a160c54089898c802700944ce80491b06365c6858146800b008c00f80131a16001418a4013800626644cb8631000212cc13187bb014e06d44ce8049134209ec11b822f012e35140a7823505ce005a004c9970c620004003899d00922684004800d057e004c1e1854503ba0b0a004c997000e056c001899d132e266400084b30c62021c13187bb014e001c03a8027133a265c4cc8d4516660eb4005832d0c62077c5f6834707da300438389bb03ca023c0e48ccd0092360c4d084431a1600241658d95028e01ec18a402793460334268802d0a8a0b2c0a78939006e0fd444387c30cf2175409e82ab06ea107c0784023932e056c003401f8006268c4cb8999000212cc13187bb014e06d43188007133a00b403a814f019a005e00182cb09a202844cb81b907ea1b2417b81910c8603d2009c025134500364cb815b000d00264ce89971332001c02489a1001201244d08053132e2664000800701a61a9a004c93901a60a32003c9990da601246c18ccd01ce342c05b83ed17da0bf459983ad068e300438389bb04a608bc6a2863d132e266400084b3197226744d08113000e263413d8743018e009a003c999132e1eec053861b01f500165f680308003265c00189990da6031402c8049134218c4420800107fe05d43608909019202e43f28139058e001400184d1176a093c02b8bed05fa086c1f68c01174a066402a8707137607940478ccd00922684000899900b203141ff81750fca02e406486d3108218c42b18d83133a342c0118d45006a16540358d1f07ea2c7c1cc8349166600c431e8315046e21e41258337082216c439282e707d100164d18009133a001403388d1020d0016111827502c602f40c7801711d61bea000c99d0006093c02b8bed05fa086c1f68c01174a066402a87071376079465c830713321b4c42080491b0626840438005100e04045998113131a0acc0008545134609fc1788d0b04a61d0c11b818d037d0006001805713321b4c420800500da085c34e800707da2fb417e821b18022e940cc80550e0e26ec65c8087093e201c0808b3302262634159804913421f3c03f816d07c6129412781e5060e1eec318820b014202741378ccd0a961cf41ec8013001a08f400f800304de26643dd86310092268400080b9027a00a401c803d0006026c349814d0d5a199426284d5016a12ba01ec57d0af20fd44f28d450469007e0e081530b6e135c09e80db0af22224164805313e61a34349812d0306241c086400d93321eec31880491342223c0db83ab03421b22003c00300ae001410b808713321b4c420806d100e04040b680070006015c1f68bed05fa086c6008ba50332015438389bb1972001400d8217010e26643698841093e01b440381011666044c4c682b3113601e400f824f03ca0c1c0248ccd0a9600fc39e803907b2004c34e8205001a000c4cc86d30092268402b808710821f3c050803f007a06ac01c83e30f7618c402c819b111e06dc2be84d7134601cc108888704ca0b540258099094e07340b389070d05003611e809d027a0b246a28234800f082c2a485450006015c4cc86d310821eec31880c500b201244d089a300a627cc16a8051007e03240e28151007a075c2db88630211001600182e707c600141d889990da6210401f800713461344026800300ae266400286310da6210404384a5000e268c006888f03aa149c001821905ce0f8c1d88545026e025c0a281490a26083433283f110b10136120814e807f000c1f1808704720134075400d8006001c4d182e707c600141d8805713321b4c4208087094a1514165800d03aa04dc1e38097084e149c0a48513076a0dcc1f88714801b134417389990f7618c40a78225032200fc00189990da6) (q (ReplayFast.packedGroup 6 0x2c1728013132e0a043ba85df04b2000c000899b0086098c04381e30a5221ec00381bd03d6030c42b4005800600044cd80430016098c00285490a8a268c6ca8d0b00a6110c16a8d45132e085c10c81fd002605646c181430002266c02183ed17da30042298c2b1666090c0cb821b12ee07941998ccd0232051a002c2e7001600044cb80051a8a266c00a86350b2a050c00680030002266c021821907da2fb4600845318562ccc1218197043625dc0f28217132e0ccc1fa839904c6005c0008c2b1336010c5f68b330486065c10d8977073206e400c822b174a038a00bc4510512138c15f835f0bfe07ec0d7855b0aae0234027837d0456006200ac003001600044cb80051a8a266c02183ed17da30042298c2b1666090c0cb821b12ee07943ba80750732021c131837d04560bb400a8017008a03c40ae82070b5a050c0278018802b000c000899b04c608cc0fd81f90016265c3ba8215042e114414482bf0bfe1654093862f042200541af8041015609c41db4015800600044cb862f057e30ac4cd804317da2ccc1218197043625dc1f68c0108a60794131837d04560bb41198281001635143ba80750732021c0c9801b0aae055c00781c7027e036c00e800304fa005405f401d927200641f584d10836074c236401b800600044cd899700ea080c09e401585721a2a002c001002a0014599899b00862fb4615801b04562e94071401b800600046a2899b00860fb45f68c0108a62ccc1218197043630ac4bb81e504c6021c0f8810100a609c42a6839905da006668f8ccd136a047411a82371a160c52002c0031336010c5f68b330486065c131805305aa021c0f8810104e2226c0b1854d00ea300446a837d116616442e884c505720b240e88d0b0fde001409e4015800600044cd804304c6226c03a800b1346265c2ef8019002a000c000899b1346265c00c82cb0086098c04381f100160dcc1bc87730b5a03ea00ac01b000600044cd804304c6268c268823304e6005403f80cf01f61f0401c830e8037036c44380650035006600189a30002266c03a86350186221c00c401b8a6a04f200cc003134600044cd80750016033426882cb046205ec0a1859507ea24e404b80ae8027000c000899b04c6021c0f18233018603042458553055e14d2005c0011336010c5f6800b1666090c0cb844d043630ac4bb81e5180226740cd83991a8a342c68f886310ca02941be822b05da0d2400483ff199a055c08c8237000600044cb899b133a021c03a826307c6044411a82c9091604f411980130c9500264ce819b0732342c68f80011856266c0218bed1666090c0cb821b12ee11340f2837d04560bb41a48c0107da32e40888009022e268400e825d022608b2009c039030d002e005899c801b000c06080c304c6010c0ae400b98020004005800313360bcc666804317da2ccc1218197089a0fb40908c2b12ee0794047800d0182030c6a2854b06fa1c1c49f89b509a236544d180190aa6004c4a4822d005d0066001854b1336010c5f68b330486065c22683ed024230ac4bb81e5011e333400c80031856266c02183ed17da2ccc1218197024225dc1be8707127e26d404381c700262524089822c803307cc245400d8006132c6a2854b1856266c02183ed17da2ccc1218197024225dc1be8707127e26d42688d951346135404382630466003400c81c7002608ec4a44019800635142a58c2b1336010c1f68bed1666090c0cb812112ee0df4383893f136a13446ca89a30036124c089822d1292004c15b831b0072006409289a08037000c6a28c2b1336010c1f68bed1666090c0cb812112ee0df4383893f136a13446ca89a304c6095c0d88113045a252400c812513410036001827304c6010c06784b7001a0612009c9a11b06004a00cc54b002604946c140138886342c077400d8a4e155c006400b80162684009899c802f000c0618036802b156c14089cc8027000c000899b01020bcc0218263010e033c03a81e303fe153410a869705ca030c01b82330512053c14082bf056a023419a82e3090a06b2005c00305e600044cd804304c6006c4ce8087001607fc10b880700da127c0fa810100f2000c4cd804304c6021c0fa816300fe01d406783e30d3a09cc14087c1002600e409e82c5055a0af2009c00307c620fc18b84c5057204cc14b846e8017000c000899b133a098c02180cf0036021c2a58ccd01ce32e41798bed1856002c6c18019044a2ccc6a28243032e0d1c4bb89571a16002400a8215002612ec0d683350596268c6ca80bb08861cf407740158006098c11282f30086021c00583e303e21f3c080801f0076090400a8017008e20fc07b820908de0ab424584150cf1007e001804304c6021c0fa8009019e0f8c0a78925057e0fa415883b109420e7c1eb839d0072061410981ea80333334599837d000632e40008c2b1336010c5f68b330486065c1a3897712ae35141e380870016360c1f1854b01ce08ac39e84f50032151468581768033000c02181370282086404b808300fe06ec010801904c6033c1f186b309ca0194140807700721992005c00304c6010c040800b044a0e8a00dc2f3133a000c0008997133620bc00d800307c6098c0bf818b01f603b413e83090d15006e00180011856266c0218bed1666090c0cb821b12ee342c666801b174a038a00dc22b0252) (ReplayFast.packedGroup 4 0x267c4ce8003001236544d180011336001c6a280c300860014685819b00ea098c0ae89a11b06110c00580011336010c1f68bed1802114c6158b330486065c10d897703ca023a005c1470002266c0218c2b17da2ccc1218197043625dc685854b1326002c1158ccd1369002e5d280e28013000c000899b00ea001c0618005110e15140cd889d05961344007800907ea0b9c1074009800600044cd854500ea001c0618005110e0b2c268800f1a8a18d44cb800b0b3e00340728008801b000c347819b113a109c000899b010e045405984ff0019003e001804304c6085c036889b00f211b2006c0330195001e00180050002266c13180430466001c0068d450732342c0cd8d1f18562fb45998243032e086c4bb83ed1802114c0f2837d04560bb41a4828104e6227403a80cf199a046411b8235110e134412881f3096e0b9c3f784b0801b000c000899b00ea010c131815c800f000c1cc80051a16066c68f80011856266c0218bed1666090c0cb821b12ee0fb4600845303ca098c1be822b05da0d24119828104e6265c03a800b0022064c6a28557022200240018d45001e01d41318043019e09bc07480e5048a08dc3e0804f0469001600180011336010c0438263000a26842a681e300ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400001040000040200000000000000008000480a00000a4500040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400001040000040200000000000000008000480a00000a4500040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400001040000040200000000000000008000480a00000a4500040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 46, 50, 53, 55, 77, 79, 87, 90, 107, 173, 182, 206, 212, 234, 250] 0x4000400001040000040200000000000000008000480a00000a4500040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j16.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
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
