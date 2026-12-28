import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2744888d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c828))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbd5732e4)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619c31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c6b8c7)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2844f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043e879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x121812)) (leaf 0x10f1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842f85d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3746d8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3346284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023f4768bd)) (.fork (leaf 0x114197) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb4561234)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61ac3184b) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239454869)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x123896)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11718d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e440879)) (.fork (leaf 0x15629451883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10d1cb)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x72064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e434859) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x114195) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc738e3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122894)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10e1bd)) (.fork (leaf 0xce19431823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1622bc568ab)) (leaf 0x1131a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021f43d85d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc8589310)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc70881)) (.fork (leaf 0x1b22844c889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb8569236)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c63857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ba1742681d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2744680d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac32863)) (.fork (leaf 0x14227448821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5702e)) (.fork (leaf 0x1b62744d81b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea39471865)) (.fork (leaf 0xee19c2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbf57723a)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c6b8d3)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee15c1b817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220438841) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xce595242)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1021842c821) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a625449883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233464851)) (.fork (leaf 0xe21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x102a03) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc6d8623e)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca35462845)) (.fork (leaf 0xea1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb6565234)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15623445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e638c69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c62cc51883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ce19c23827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1a432863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb255d2b8)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1be27c4781f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d239c54869)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd1d9c336)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda1341680d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xca58d240)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1131c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c460881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ce39471863)) (.fork (leaf 0xf21dc39837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c63857)) (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c27847)) (.fork (leaf 0x14227c48821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15a2744688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd95ab248)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742681d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x20238440861)) (.fork (leaf 0x1822844e891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xde1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d2394718c5)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x118a2f)) (.fork (leaf 0x1c61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61d439853) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ba36c6a8d3)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2844f81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c871) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x108153) (leaf 0xcd593242)) (leaf 0x1141b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45689d)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x12e25449883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c6589b)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca29451825) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1b434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422644b889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1101df)) (.fork (leaf 0xfa1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb5563234)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61ac2582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12689c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629c51883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da344668cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x79072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1da39462865)) (.fork (leaf 0x1021e42c839) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a632c61883)) (.fork (leaf 0xea1a432863) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x112a23)) (.fork (leaf 0x13e2644b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb155b2b4)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3184b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1422741081d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd159b244)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2ec578ab)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f42e83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120890)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae31c61847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e460881)) (.fork (leaf 0x13e2744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb956b236)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19426845)) (.fork (leaf 0x1822844f891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1131ed)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc35863)) (.fork (leaf 0x1101a1) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e43a859) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc05792f0)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc31853) (leaf 0x13783e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d239c728e3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcf597242)) (leaf 0x17a2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c32863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a625c49883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c71867)) (.fork (leaf 0x10a17b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758730c)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc7e881)) (.fork (leaf 0x1b22644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11b806)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be3646b857)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1be17c2781f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e634c59873)) (.fork (leaf 0x16224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x10e1d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x110a1f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb355f2bc)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1941a825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd2d9e33a)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619431823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da394668c5)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635469853)) (.fork (leaf 0x1d21e434867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4d897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcb58f240)) (leaf 0x3643c85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbc5712e0)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x114a27)) (.fork (leaf 0x13a2344580d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12581a)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b21642b819) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x19a2744888d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b235c2c857)) (.fork (leaf 0x1422744c821) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1a433863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbdd742e6)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xd619c31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c668cb)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043e841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x101153) (leaf 0x121892)) (leaf 0x1111b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842f859) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e88d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431825) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10d1df)) (.fork (leaf 0xf21d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb4d62234)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd618c2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd45a1246)) (leaf 0x16a2944a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12681c))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x15e2444788b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0x1da1b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f44087d)) (.fork (leaf 0x16629451883) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1181cb)) (.fork (leaf 0x1ce19c31847) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x73066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e434839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e80c)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1a631c61883)) (.fork (leaf 0x103163) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x115195) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb0d5a2b2)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235462895)) (.fork (leaf 0xf61b435863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd0d9a244)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c434831) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2ec568ab)) (leaf 0x1161a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120810)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8d6a236)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x20230440841)) (.fork (leaf 0x14227c4c821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19a2744680d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21b43284d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde1ac33863)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x5d03a)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x20220430841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xced96242)) (leaf 0x1722d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625c49883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e234466891)) (.fork (leaf 0xf21a433865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12222408809)) (.fork (leaf 0x17a2744681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3a473867)) (.fork (leaf 0x104a07) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc758723e)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd219422825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6d66234)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844f89d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da394668ad)) (.fork (leaf 0x19623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe17c2781f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e638c59873)) (.fork (leaf 0x14224447889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1aa334628c3)) (.fork (leaf 0xea19431845) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x10ea1b)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb2d5e2ba)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd259d338)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635469893)) (.fork (leaf 0xf21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcad8e240)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19231c62889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d81b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b435865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de39c5786f)) (.fork (leaf 0x19a2744688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd9dac248)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4f01e)) (.fork (leaf 0x1762744d81b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8bd)) (.fork (leaf 0xe619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23746a89d)) (.fork (leaf 0xf61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2844f81f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c861) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xcdd94242)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16625449883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c698cb)) (.fork (leaf 0x108a0f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1a432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722644b889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x116a2b)) (.fork (leaf 0xfa1d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb5d64234)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0x109145) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1662ac51883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea39452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c632c61883)) (.fork (leaf 0xd219431845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea35462895)) (.fork (leaf 0xf61b43582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239c64869)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd1d9c244)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc9d8c240)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c470881)) (.fork (leaf 0x17627c4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb9d6c236)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c63897)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2781f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x11218d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0xda1942682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c440871)) (.fork (leaf 0x14e29451883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x6d05a)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10f195) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e636c69893)) (.fork (leaf 0xde1b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x122814)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16626c49883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c436851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c578a7)) (leaf 0x3482d0560a814a28842024)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021f43d875) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc7d8830e)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc78881)) (.fork (leaf 0x1722844c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d432835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb7d68236)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c63897)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3945686d)) (.fork (leaf 0x15626c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x10aa13) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744d895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca354628c3)) (.fork (leaf 0xca18c22825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023f4768dd)) (.fork (leaf 0x110197) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x11a804)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239464869)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x123816)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe61ac33863) (leaf 0x128820))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8c5)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f841) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcbd9031e)) (leaf 0x3642e85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e639471863)) (.fork (leaf 0xfe1dc39837) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbcd722e2)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3282d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844e899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58477f4311938e271455042df8e8e1ce416f430f949a292c5504305937e2a4a181ca9313762d444df43018a360e3a17fc7af0e350bf63a488330f221e2a17dca890a42085217cc7910f2a2a8217bcea509623a9a0b0cefb02c23bf2179c7bb0f720502178c8cb11920502177c78316621e12176c2ed152909de68882771a250bb62b4855c85d720e440042e9919a0502172c1610b2d0b8e2ac8a9485c30d241a2813e854f0d3415342df82ae1ed438f871a85b72a543da82d7947a288210ac21515110b1e4c0898302810abe21f85830aa90ab64a9895915410aa648182a8855724f449b8aa08553241c0a242a7869604fa151c73913061c6a14dca890f1a2cbc3c34297887e2a4c219844f15222924147c865051327244ce427d916222d40a042798aaa09d61df83bd027d09ce21c897f1521097e1cb839d0285096678e8f2c832b06546ba4255832a35ca123c1951ae1090e0ca8d6e81cf039c646424181ce322a11fc0e7191108f60738c868477039c642418f831e31fa11bc18f18f908d60c78c7a844f063c63c4225831e31da0c8c19118c1087e0c88c5e8437064462e42198322316a109c19118b1083e0d38bf88417069c5fb4209834e2fd2100c1a717e507f60728bd6834306845e341f583422f120d1c1a3177106be0d18bb6832f2ea40d78197173507a60d78b9683cf2a0c43b41e594fe1cba0efca830cb9077653f864c83b7250454741d9861e21a454841d58d2620220deca890a36148c54981a98e6e1e2a0d2c51b06560e220cfc6f50dee2a820cec1550c7622ec31841999b120cb46c541959ad200046b5419386d601241b9419198aa055c62b418f98e631d40c6c18d0e76063c549418d831a2a220c3cc6315b63192073cc8102b6320a005c00b187630a2005c1bd01ce069c5fd819b17da06945ee81a1179a064c0c88195033206740c3800b1e563ca45ae400b80162daa0c3c18716f106760ce8b82833306645c84195832a2e820c8c1911761064e0cf8bbe81cf069c0cd80e50342068c6078c1117fe2fe45f48beb17c22f645e38bb90352065c0c98b9917362e545c480e7170d06a65d48ba5035106f66128c14835f06bc5c28147170d06be0c98b8883531b2454341a797de05645f8419b81ca06945ed40e5834e06a40cd819703262eac5d68ba517322e6c5ca8b8901ca2e1a0d4c1a31775069e0d08bc8834b06940d1819f177906960d08bca83472ecc0018bb483432f040aa8bc2833f06440cd8bae832306540c88b9e832b06640ca8b8e833306740cc8b80833b06740cf8f291e4e2d6a0cfc00b16d106760c38b76833706440cb8b9c832306540c88b8c832b06640ca8b7e833306640cd8f271e4a2d620cdc00b16cd06660c38b74832f06440c98b8a832306540c88b7c832b06540cb8f251e462d5a0cbc00b16c906560c38b72832706445bd8193032a3c8478f8b52832b002c5b04193830e2dba0c8c19103263c8c7908b548327002c5b1419196e2061e5408b6c801729f45af400980122c54005417d80122c4c005416180122c44005415f80122c3c005415d80122c14005400780122bcc0054005800a2ac4003415b800a2abc0034159800a2ab40034003800a2aac003400180022aa4001415780022a9c001415580022a94001414780022a8c0014145950629fc54e4143950229f454d414194fe2a0c54c413f94fa2a0454b413d801629ec004413b801629dc0044139801629cc0044137801629c40044135801629bc0044133801629b4004413194d2002a097ca65001504b6530800a8257297c005412994b2002a093ca01001504964b4800a8247221c0034121910a001a08fc87f000d047643d80068237215c001411990a2000a08bc84f00050456424800a8227211c00541118e86001a087c73f000d043639e800682171c6400141098e2e000a083c71300050416388800281ff19b400340fd8cd2001a07ac665000d03ce315800281e3189c00140ef8c42001a076c61b000d03ae2f8800281d317b400140e78bce000a072c5e50005037e00385e30009037600385e10009036e00385df0009036600385dd0009035e00385db0009034e00185d70001034600185d50001032e00185d10001032600185cd0001031e2dc8008818b14b400440c38a560022060c429001102ee21280088173108400440b78682001205ac33f000902c619e8004815f0cec00240ad86720012055c337000902a61998004814f0cc400240a5865e0012051c305000102861818000813f0bf4000409b85f6000204bc2f90001025617b800081230bbc004408f83520012046c1a7000902060d2800480ff068c002407d8342001203dc19f000901e60ce800480ef066c002407583320012039c197000901c60b0800080df057c000406d82b60002035c159000101a6058800480cf02b4002406581560012031c0a900090186053800480bf0294002405d8146001202dc09f0009015e040800080ab01f4000404f80e60012026c071000901260368004808f01ac002404380ce0012015c065000900a60318004804f0184002402580560002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x58e0ab81c5030a058a2d4c2b502f2094224cce2d1c5e107c24c45a782aa18d431845a182aa18f4318445195121e3c228408382aa021c041459b9072124a246ca930b02123222ac00108a9107601d841c87b32a340ec830b07b223722cbc1550132020a1f1c15501050cbe1f18a94801300241974595801229aa2c9ca95147225ec51042a382ae0a8a157c2af152916463ce8229188230fc37984a902922a122c7c6990f6206722c6ca8f12562cac499457f83de2b640f842df93060b7a17ec2fd151102ce0ac80b28af71e1c54445798f1a2a222aec55d152915562aa8a948937126c54945758f162a222b6c00110b115ae4ce8a908acb26ec549456193862a4a2acc9bd1525155e00288888a9b26e4549454793822a4a0bec17d0b6d15164708a8c8a772374546430780020c1a0efc09d03bd14e646f8a8c8a6b000c311453392562a3a298c92d151d11de23b8a908857055c0b1415d82ba10aa07bc0f7150904060808a8481f303e454240fb81f62a12016c14700590d0e002834288fb11f4548449d893a2a4a252c4a5152512862508a9285eb057c29a4007800e0bd2297c929151d14b64cf8a908a572684548452993462a42293c17d14c514660048a6a8a2b287c54a451393322a42288ca271529143e5118a948a1b288454a450b8aae2a52284c6e1150d141e0aa86308a0b1b9454344b98dba2a1a259c6df150d0f7600485ba843712cc25c8a9e84132a444f583dd0755068e10d8209189630545438c29185e30640d1850397fa2ffc280c697151d08261048c2889ff1ffc59a880289fb0d3c1a8813e89f72a4c2c48a930316063a27cca8f12522d0c1d244f799861e5c66244f5886e04fa271ca890f1e06a226bca89053604343c9814489ab243c48a8aa088eb11d45d34209841230ca1aac3551de1134e1aa8eee88c7118c5e9445988b22f8a268c03b009e0db2267c26d04d6050c18683cb06e5131e3c28a88898b093c56e8252897b376c1cf8ddc897738b44848e2e896f2a3c4958117076112d61b580ab06d912ae1a9892a89531e941188145000a050a251cd4f08f2353224fcd2119fa341224cc9111541125e4a0893b068e0daa24ac8390ff9124e34987fc891f0d4c494448d86561292245c373156a0dba244c09304b9121e51e8a8c89072a3c15583a488ff24144808aa088f714840d984f288f320fc54344098aaa2a52105c17b06cd07f60bd82c503d9069e30c838e83372a4421984768323127c549418f8a4a10220c3c1470be5039e45d88b702810396547892d168a24a2005c18708f2039c0c781a118e2064410581fd001603940cd81a718a2314c60a847b17fa30fc5e780cd150911ee5eb8beb08f62ffc6208be10d7a2a1a23dcbf917ce2fdc6068c21185230da0fec1fd180e305460e420b982a082c6108c390016314a23cc1c11935061e6568cab08f2061c64e4479834231b411b8241043f070464c41a1843e11e41048c390342082c6114479989e08246198c288413068460e8c148347065c60141a1832e07f46044197841211e423d81a1034611d40cb447b88c62f5223cc45917c911d623a8a87174a18645d1447595122e9402c8ba288e3356c0038d5c88df365c0028d9888db36941a98da688cf397c20a8e6086ab0d5477684191dd50d561aa8a9488cb3c340be8f0e841f3c540048f16841707f4606820f08b2066c5f441fd8416119423181fc88cb11645f34463979e2a140458bd08383323c0e08c9088c309b4127845d81122a1222ccbdf013a2f8222bc15902851156192834f060d114e54a88b907c5114639b8788889f3a942618ea688933a9425b8ea688632a342138b4711c110a6548899f167e2682213c8d9151904365448315021a1e1a212c589072a108e1c284218126050a1cac1830729107e7168e2f122e2a3220ec23103d5106e54a8a1f168e289220cc56b082f0f7454844138ab62a52207ca870d26103641c86dc81530f9c05483ec88130cac24d43fb837607ba1f9c8bd151d0f7651d856d15290f2e134826b04de050c1d683cb153d02d61b98193152211fc23b80b507b90f8e51b8973144d0f7603f814287b328dc54843d7836e13a21e9c173043a07ca1e6c26b02e6094a1e5c3af06e50f1e25684af02850f1605e80bf027d0f0e226844b027d0f0620a839287772a34433893b117228dc1d843b9951a237c59f88e081eb2a1c36f80f50db90ed612f836c8763236c54643ab93362a421d2c92f151d0e561358264870b09741318077070709b40a1437b856e0b343ff43779d4a27347534371922624640a24367849a2afc128436586a613b218ac783151106ae2778aff09d105d60ad84af02ea08a40d5427384e613a2140cd110502344a108c7a90f5a2a82053ca89062a148417d83890422029c03a814285d3233c1744361911605021acca8f119a0d621afcef30b163bd21acc88b12550d567758eed147e2a321a5c78b16361e221a0ca930a3613b210bcadf042d0cbe4ae832e867f332466e433d9a2209c4689433b8e92201a19cc43f0a36139a19bc8e315190bb621982ec866b15bc128433389922a7a198c74d0e421c6a197c84114d506f629081bc86533b540af8ed686471cdc0a2431d9d4a3a9c4eb89d902890c6e6ff8e14863339ac0ae8e6c86273bdc1894317887e155218ac521071905860b08f008627)) (q (ReplayFast.packedGroup 6 0x1afe0d984ec84a7022413682528d7b05e401e81f68d7712f46f446b9897a3792348c1610b660c4c34844c1939a130454945b9952228dc42f83aa801706bc2dc800b044632ba005c1f50015096673b84391cf106be631817b18c9010612c8041035d1a46785820e89e706ec28d84f2830f1a4430b81868d6f2a1405f82bb006203e235ac4f719391ace549832b0d63146c24d46af80621ab60bc81ec8d5706e435146a9808a00bc016418f831e2a4a05dc9e113be051205cc0bb01720fb2353c41512b60fc2352c68d0d220502351c03100591a8628480ed09711a7e01a802c85df0bbc544469d811a050a336cdfb1c263894336419789ee32c4236414b982a065a003c14b000d00fe12c803f035d1a2e6f286899b76373a111ccc304463312343ce2d080638ba342ce891d351a0e044828509891a0666187a5198919fe19683f08cfb05e4125455f8ad2157a1b8ce2d06e238ba33dc17908f903fe19b80ff076119e6661879d198919b62e985fb0baa392c2eb82430cd919de6208c3f029f05240a781428ceb3844339ce251c7119c66bb86631af119be28d84f08cdb176c73f86691d1a19ae74e8eac8cd3178423381610b66087c18982408ccf33c46824665837606aa2b9c6590a0d105e2b984168677204419d466383b22a3232fc03d06d519761308adf04c5196e40887491011194e25a860b03dd193e54a8585081105460a98151153d19363ab81bb0ff9106651b8a950832104a325c7fd1666200a324c2c9056a200a0c0c26b0302085a323c7550ea60502322c62115121d5c2744641836e04fa31fc2d9056118f63a7874d028117fe544829b0f2a1e4418741878bfe061a31cc479013a12e231bc26d0126098231aca8d0c762924318ca8d10ce17e2317c97512ee05022b6c85d0ad918b61658a9e8c5716142c585148c53058c09f46279392272c0a245a78caa169a312c439085a10fc5488a390a19188e23c82d91005099e01d857e842f09945648266842b2a2410b82148c4313a457584f089eb10d427a461f85aa0b9c54f461d906a2034400461b813a19641f54613950a0b1404380f88c2311e416c87fc8c1f20d4405880285a30aec16888028c1b05e40f58ae503d9182e10e82210285182645088a307550f8e04c808707c5181e162816b03d9181634585068c0725ec4be81408c03250454645fd928224ec542803d06d917ee71d8e211c0638322fcca8d12760ec22fbc34709d917d654985890312126a2f9ce091c4517c67048e1c8bdf37846fb45ed9b6e372a11acdb71ba1080610082348bd7345c69645e99a2e34ca2f3c23b1a0117966768d0088eb33b46834225844a33720e0c1c1197511c66508cba88df070465a446d994232d2232c46508ea34ba232c46508e23462232c23b08de340a11dc23b08da33ba11dc22508ca337a112c2130476332a109c1c1044a32da0e0c2130382328a254c79d045212a22f1c75510721a3c3fe42ff8ea625dc0ab87390e460bfa198c15712fa1ee4198446392ce194a22cc9fd10f10d564fe89f483d3296c4184197832e30bc0f48463188d084e0cb821308b230c2194c32906a9128e25183548b6b0ca42da45e1894616d22efcea11d6517767518eb08bb73a8475845d99d023a4a2ebce811d21175672782468ba738ac71f45d19c5238fa2e7ce2b1c7917367148e3c8b9737fc70b45c99bae37b22e3cdd91bdd17160cc8dc2832b34e40ca45c39a7606522e0cd0d1a4516fe6878d248b7b339467c45bb99ce33ea005c00b19ad16e60058cd4832f16e40cb8c048b73300460d420f9e0a083a120cf03041d08de7828f08843f3c0c78441a1834232fa0fac1a11979002e0d0800b1981068e0fa8ca4834316e410f8241046e068c0d08c6e8b7307d465445b783ea329a107cf07041d058677c816086ab3ba41aa45b59dce0d52269cee509a516ce77184d286533afc19444a39d7a0ca2222cebb0889119e75c844484ab3adc12a42479cba091a121ce5b04850c6672c831908ce399218cc3191ce106666c28198847f360c11f423d9b0208f211acd7d046906566a58194844f352411342199a8e0862100cd43040111d668a847199fe11be675846d99b61196663823b996608960e08c9e842731140f441c188c6070411d822518ce310c10941c18382324a231cc2d08b3300460b41af972a06ba12ccb93035d083e12c820f08ca3c4a107c20f1e35096612c845908ca3c4222cc20f1e310ca61948ed31d823b22194c3291db911162228ed11d823b1a222c3291db5095612a8ecf1d823b1212ac3291db1091e12384671cd1091e18c8e748487090c2338e6684870c6473941998486091c0cc8d94848f11bc6d1424388da36c211fc23f048606646c9424388de368211fc46d1b5d08f611e823f0332364211fc46f1b3d08f62368dac846b08d411e81991b1d08f62378d9c846b11b46d54195832a08d42518d58846b11c46b3422784aa089c2518d56844f11c46b24219848e08642518d54843311c46b14201848608042518d52840311c46b041f583ea08fc0d18c6b046907d60e08c9683d307a411e8227043231a20f4c1c1192906be100845908c607d40d781e908e910e62228a93087225e454845b19d96148c76645af9caa394c0ed8a8c879709b41e545ad80061e940cf86150c4509e654a858104f116ae54a858504f1) (q (ReplayFast.packedGroup 6 0x5020ecc08b0bf105b649d8a8c80ef05ac2a781d90b4a05b403b8a1b0bc62a1a0ecc1631511064e28d85f682db06dc03b806b0b4a14fc2a785490aa210ac0c68a1b14322a3c0b68699038e2a340c985230bed064e181832d150e186c2c785a103e21c4c388416d858e071c5494077951e01dc3498a8680ef01dc542416587da2bdc1f5407780ee064c0b2866302d905960c98165079601dc39f806b03e2055c54782e90b4a16642cf853f0a9e15242a88559038a13943a88a890e2a0d9c0ec8a8f142e1ce439883f083b328a432587ff025e20cc546871303b2022c0c286c90a7604a4267455982ae10ac0e3818d1526058c54487150ab20d9a0b7c35305f505b60b6816f0ad507c60db82c500dd064e1e5807702ae1cfc03585a50b32167c29f854f0a9215440b587350e160d9c39e81f1032610ac0e3818d1526156612d83ed0e021a342ac867f05e5064e2728193156a097c1b7473d951e055c1748a8d0e6a1c2c27c893b06b214cc17983531452192c393873d0ea211dc3ff88670e891cf6380873d0e851d1636487128e870fc418f81428797055c547873f05d2105427c852f074a0d4c30081650cbd064e1b9819307951c2e38587150856071454441f18b4a14fc2a7874102fe1c9c40881670ffe1d4421541658a9e07c40bf8165036e10aa0f8ca8f02ae1cfc17484f90cc60e94300852f06a601dc0f88a8f02ae1cfc174807709f2198c1d28601030a0c340a18039076907c60db803d096a050c26881f10dfe05b42b547418f661c9a03bc5a50a7e153c5088743151a28f451b8a9102e20d9c03b8a8d0e8228dc548817102c51d065448749092a2a1a03bc1b7058a10ac23e804700ee1d023a1c53f151a28dc548817103351d060578142899f09a4137860112760aac0af8a9f099e0ecc386467f90e619fa39fc5a50a9e1d042a78a17068e06dc0b5842b038e063439f474182d62a1c2f1816315111cfe27685230a8d06160c28a908e73256c5434731865a0cac2b0ca930ac22cbc2ac406b8a7e1cc403587390f6628441798a85151e2a3445c86c7151a0d1c393825f151e22e438f814300720dbc1da81d90c021b2438d4739950a05ac39885a50a9e1ce43258163151220e4543473d88f2105417d8839150d0bee544804b0a420e3402782fa8e772a4451b897303091ce60db803d0c0d022e0458a848e6b06dc542803d0c0d1cbe05d800302851c361b68039099d1c2e38a870b1511046e1e083a4816b1ecc51e8a2880d72a3c398854f00d62a3405a81b7023506162b58b2d0a51046e445811906a62a3442f811b152606144458353151a28dc42f80cb01a2180c45c817b02e215ac0b3870c830b10ac0c6817f030a2a24397830313f613b2397ca8d146e22e4386ca8d090a0cdc54286010e3e1c32242c9190c4e11ae00183fd0285046e28d84ec816b2a3c45c85330c0224ec54281b702d610ac1a3871f02fe1c32037c03d03d901ae3988a8f151a22e429f854f15221cbc035898102362a4c299860112762a140b8847d078e12bc01c83b480d72a445478a8d117214fc2a7806b111604640b8819b08fa02b439a8079031a01bc0a185f70006148c2428305152615344eb89d91412051448c83370e722a12035ca910e622a3c54688b90a7e153c299860112762a1405a806b033611f40568079028600e41da40b5868e1c7c05a873b08d606dc215473b88fa05a4386472f952205c439747398c0200e41da47358a9e06dc215470d8e1a0ed61a383b48e632a3c3498a868e5f07640cd472782ce1c9613583668e432a442a2866302e211da38fc0ad0162122a38eca3914511c6e0b58719858a092a38bc75109d91c563d9881109fd1c4e166824a8e23058c544870f8e920baa386c03902851c2e03581628e132a3c1e084f90e0f1a4c5434701949e1c02382c973149e28a2381c693150d1c060e38a928dff05ec0f846fd9022205c0f745018a022a1a346ca4f05e228a22b9c68d0ae51bee07c806101f51bde6618cc5045208c40a146ef83da01ec0f7466d849601f41274669816e050a2d8c8390cb516be1a384ea8adb05e401a81b903d911be0a58c2885d71a4c175422582b605120d7c6030ad900fe0d78caf150a00fc60a846f15120cfc35a822484b316c42d782591bd637f46f2866c8bab16c433444a38b62128a2e2c5af0ba909562d88254863316bc18c45b7835e16da100c671040108f6338823c847f19c411f41f58ce217120e0c1af03e9068e0d781a2808301040d781c0834306bc0d045e7835e01042f346ed808206bc2374465835e010423246eb835e01041124213835e0104109414b835e01040a5423b835e010411d8d068b7b002c2de45bb801616ea2f0c5b10bc10ca62d883288b6b16c42da44458b621112233c5b108cd176612c85d88baf09642eb42438b5e090a123c5af1ca2091a374c2591cf91b9e12c8e7e838f0624215404783da011c0f941c38386071c09f46e5839e074409f46e389da2bb427846e1867a347a36fc9210a211b7620a895b06560f9a36dc2bb037607b2306c8bf118205021ffc03d058a1832146cd11051a344a1fbc3f707fe2a7a2adca950b0a156a36cca89107215e22dcc6030b72050236ac1bb09d22c2c27546d38d9a0db2368c2c501f11b361cc839b153d1b2e12f832107251b2604583b08d8f2234362c93b0a65) (ReplayFast.packedGroup 6 0x15a4128425382f2094a2b0c4330ad219ea08fc11f02461582129c2c504a5036606e80d902f605dc2b586271521203e0bd856a901714841a3838882c705c40b148098c1a2a32237c46f0a07140c543412199e634143d5411d823a04842b04807951e24ec073858c8fef1cac6e9467b952219ea3f9c09907cd1fc621985d8850b097c14286cc8fdb04b44004427951a109c5a2853a8fd716943f147e78866169433247e5951a24ec19b4187911a061a3f1c1bb09d5151e18f8411072507260e4863e860b0c145a085468fbf05ec0bc83aa8fbb010c013836e80eb0ff448980748fb300dc01581ea8ee71ecc27f46718432346c698422780e20972033c067028508663388218832b19c42df8d0b032a347c0fa8d350b92089c18d872b0b9a374c3908de90bb637f43b985d4840319c410047d78ce2089a2e1c6710b850896338819480eb08940a1407380ea01cc0f947d1806e08c402647cf88561f3613a82e28f971054353805f0cfd1f263a9859a8f8b10fc2764057885a13b202ac05500ae0f9a02fc3f100be0f9a3e1cdd50d750b5e54a88b905ad145654a88c50a291f0601e86da8f7f2a440bb84af08f9130625d8e1887970f2c26081428f6b180429988b915191eb60dd84e88a27144c5a685648f570cf468d472f89821cba3d4c56702f9144e46a88d30a25159646a88d307551536549854d169a1592382ca370e091e7e54784e50f7207c23cac80d10362a823c8c6011276197a2d8c7b30b611cbe1e5872e8f1b1a6c36346b195261ac428d807909491e2e2eb846c8f1306ec0d546b18d622a4a3c3c26f04d22a7a3c2c015002209d23c1c40702d91cc613680890e611dfe10b826b084519c669f82c91a79068633881a10efa32e20d0c1a119a11df66618cc519622bc4657477b9be637c41f98a8c8ef32a4439688670eeb144c5a683aa8df30c7c1f880b107211bce37986f90289071e22181c68cdf0c2c1b5452b887e19ba292ca910ad62cf429542ed85da2a5202dc06100ca016c059418f9526063c292832b160e12723b9ce111d5a389474e8e390e72133a3b8cc9d08e233346678223195e11b23b6ca8f0d2a0ba4297476386321d8671a8e37097638642f8405980b22a1a3afca8d0ebb22e4547475b951e23144ad852e8dcf105426445d9952a15a428045bf8b7e33f468445558b4a0f0c2aa45d7950e30a4281814a8b8b17142ec4247848e176211ec2470bad086610c823c8383070466846718342334a2ecc6e70bb108fe3738e8e833308fc33881991b891d2e11f8dc08e5708fc6df42439c9a090a34bca8d06e21e8c3cf84988d2b1a5c54342fb8d2a2a1a053c2fb014d035e06b872a835f03440d745b98b722a422b9c8af0c7615ca05ac8b90169061e3a581868d7b0b1435e46c78d8e2a3a3acc7b10c761812355ca95146e25cc510428f851e2a4232ac0bf0d5518ce3d886550c6618120eec08b03b911c62db84708e8f293c2884745947a143a3a1c441088604fa3a0c7b30a191cfe51b8a948e7b10fc54947399c96090a395c72b15210ae6028802c85670ae41598a9e8e57189c395856a8e6b03bc07685788e630adc127443d887610f409f47218b8a175a388c5210d7d1bae1bb8a928c33084c375833f044632ba02cc0590c322a22385c95b0749016e02d805d049d1ba671a83198dd2391c18c406380c614f456c84608e03330c1088cc480cb0194034824e80c30184033824e8ab302742ac46c5803e007433b8a848d1b290c29340638a7a1a34031824b058a2a12346c3671509157645e8a8c86c322341b0450b89da1afc3ab8a888a032a542858b010ab906e62808bff08dd06d60da81b9027d19fe05881428c37092c03182508b2b341468d4281806e08840fb4277850209dc54f438384d60e0a07bca85007a0b1407b455984da02ca029ca8900a620e4263454f83a200341a68033059913560a082f30d321ff2258ca8f0d2612c2264c34703490d66547893b11721b1c1ac814089872a4c4b986270a8d12c654788c512b613e2247c38f15ee0e32227ca4f065d0cce54788b90d890b3609f83c500590ab60b581f684570b3415b82ea82df3a94753844f0665013615d81ee8093012402680f6829b05bc1d24077845608bc54f406b8a9e14fc2cf85990b4a2a3c0358077150a0ab40a68693150d05b62028a9e829b2a3c2ac8a9109621ecc3a0816d02e2066c23e8367061a130c264826902862a7c01c8405076605340ae836d082a123a258ca8f0ab22a442588171152112c60cd847d061a12c42668a8d02862a4c00189d713a227644ea814502c62a2427f861b0e26022c55f85a10c96206c406883b09aa0aac39042ad82d60ab2268c4b509a2050a267c6e71d190ab6547854f02c62a241568693150d0ab6542807700d616942a8853f0a9e15242678a17143a16540db82ac8b2b0b142d044cf89fe0b242d0864b10722a1a156c7490f660d9c2678a8f0856071c12d8a93138a271c2ca8801106620ec33f82ad13d2149c49e8a8c8cff120c5464595951e1fac406881b151a0ab424189f90b290ab620a82ac8c37204440b85a1836e01ba2acc8b9151905b65478a1d02da13943498a8689cb2a3c1ac8533111a0bca267ca37151912fe29085f6855b0ab41f6416f8a6610540b7449b9526147424d43cb897e2734549407780ee2a120f8c69b0d32)))) (q (q (ReplayFast.packedGroup 6 0x15de2bb8a9490f321fc54645138a262a422d8c6930b61035e06d80d6835f032c0d7482f859220ba2b0c353111d0cb62b08a9083cf0cb40f345e790f22a32100c5e70401242618c85f31c69213e30a84b28eb3021c1254153988230fc484867682a3310461f815302a21e1c3ac467d858a19f20d8c84f1d4d06b60d881ad027d22064408ea48a33294428c491b8f0e231a485cd1b0bd10eb61d6838290e30aa43138871028923f6179870491e70514002838291e31614435467d8ad219f22eace9515262a4474183770ba9234619f84748bd7076c1dc45e78bce0cf42f5415d87ea0572451c61706290c4e2678e891d3a3a6c7568ea908ce0c4a441c98d1105153647888f30a9921c643888650aad19d642286750e711dc63b888469097379c425467f8cfe0fc2442c25f06e91a2e34588a28cab0cac44244d38c2a1412265c33f09963312194cc41187e234433b4313865209540b084d3046e0c4c107459180ee050a266c0590ca9132e64e859088af23f4100431d9d4a3a9c18e84cd0996115a484c0050de509fe01a836e84f73444689827f04f6097a481c23f1d3923f645a85ea91f736cc6e384bd0bdd23e66e788d682a731040a98c3e91ef0cf468d48ef8a7e092a474ce2d1c5e239e1fc8401153d239601e81ec8b230cfc1af85911985238e69a87d684cf2324133886287973a941e58ea6902705e440948e186fa122c542467f80be013c33f48df999a211a46ec6370795236e3c3824e91b312a466247f3877e1fca46bcde51095235654a8a3d0f6e1432026c03d0099234e044825e91a3056c379419f833e189a1d6c3ad0f0d017602e806902c908ee679823a82db1b340b68372919710141b948c99c5a38bc431840107f201da440c8811d4d231e1268ad9049d230e19f8cf2917b19740548382916b0cfc2f248b180f2098203ace2d1c5e1a1c03a48ad89a60c4a03ac91900e920a641482609157179441248a99b9e229e71088a59bca228e4258e0c9143011c0a146b98d72212a263c615098d226618f8397072116ee0b9825e8adb330c66286f702b21e7211dcc9d03460684424846f0ee2211c67b87bd1a6a1f5c3958dd30b7616fc11281f50b920c6c70c819504b21a1c4308dcf0dee36ec11d867088430ad42b643ed87e20fb418f8420843334c410c4893867e33cc682466987e2017c334488980760e741b746919c4a174c2fd87210e72176c2678e9d1d5a119c34848878ade09bc2d44307864a0c1a2bbc5770ac6104a442c05f04bd19ae345884a88cb119410045d58bb6133c33585d49107263c19b4881899613340a1487f90ce28dc07f487d9d4a02ec753462d858218b243dc123066d21e67078e211c061d82426c84d027d21de3498a8690eb09d42af47a98596101c3d447598ac6093a32cc1410cb21d62437c839092a2cdc400483f907e2a422f7c5ed0bdd21464288a908e832a5451e874090db15bc366483b9a2209fc689451990761462435c181084521a65258510885705c421544d789c62a240a2861509ad1ad665786b515111a2e6e38db3097a1a2a35ac6ed0d69218e343814310c338b41fe8e2e8e0b22cc38246b5867e1ad41af46b99b8e36f46e786b890bb257c28c446b9c5a38bc343846b06e121662d3862690af162c2c2832e90ab18540a2479d8f3a1e940a241c782d6071a429c16b085503b607680ef0af521460bc8618909f27444ea8aa0805b00d4016838106dd213613a84548b6716cc189477b8a3e1b3230cc417146e11da281c2c9056a1ffa1afccd90a0618620cac77b06be065212cc77b06be096201fc50319b200fa2eac35f0ba917be3bd85ee8b971dec2e5431b8ef60c6a020c5030081179e2818cd90bcd1bb628186ec88cb140c66c84648427140c109414b8a06052a19fccd9067d08ee66c8503047516f666c85bc801733640058ce519f505861af816086270d7c189484b8ef637ea424ccd919c5211e66c8ce0908b1dec6fe4843882e15a4286448182f215a42404841843a07da182ca930e6e272c182483f82f215a423b483d82fe10aa348c35f0b6a1a4241bc17303e618e6040825081770f2c0ac80ba872b060c13583950c720982419ca8d1522219c085814101ce03c4318410b820e042c1d547e585420a943f2851b09dd20c651b8a8c905b336428186ed04460cfa415c9550f2917a62f482189053063418a482780b20c52411ca9514721d0240fc41512b60fa21eec41107b91f96221844107891f1e43387e48e8b2a5445c87448b77336467185ba8f7b342c24f473399fa342437040d981b22a3a320c18d042d118e1c184c4823f148435f411d8a3e145c3c341098a3e1e1a06fc03b0769036608f811d01b203c421340d9823a047c06c80df084e1f4c0844289899e3a72084c0dd104e118c3e387bc81b3047406f811f1526041c08482890f5e2a542b4843301b215742c282e281b32a542b480050fca0cdc542860101b21c94230822b150d037e08f811d103e1f9406f41e5837e190206fc7b3023e047454980dd01be208c144881d02f6041c0f2873308c6209e21380f103b920962f5820090471ecc40f811f023a2a4c2888569000a0cdc542860101b2094c392c14300720ed206cc0d90e49208609f83c504ea165a40fc8b91519207654889c903090a261448a9090330c941c4481799d20cf467885949027) (ReplayFast.packedGroup 6 0x1942a9854b16162a4c26d802d06a61ecc3828a85091600f429088e106f22a2443b805f150e097c41c82d10ddd031e10f824080cb2a3c64e8c1508de11c41a98a851c063904245865f007a3b8401a8b0b15260ddc2198e831d2a136c226844b1d6a36cc0318dc70a4212f413d837d07020de45448caf08da211c0638c9d08de11c42908caf08da211c01a802d06a62a1443b8dc70f22197c7708eb500c633f40678523087214845448b0b060a12ec64e81a30342002c67b85bf09160e7c1c084bd1c06390401e8a9308663a0c26d844d089636cc045864300ca21c4685849f0d0207d419f85c9063604843eb872b1ba637a442485cf0e42175439c8e391c4e383446b8dcf1b760864693854f1041033e2f588ed0749031e2c287f307860b343518d27019e2a1c6148c3f099608ea032ccf3067e07f414b888e806b00b40318035151e0d4c3d687b30c8a1884544859b150d00d6031835309d206fc1eb85aa805b1204016854b0aa60d4c26d80c70a86238401a82c5150900d6444883707da01940a1825f063e0dbc3f980350785031e1a98a87151e1a4c4ad83a50f222a1205cc5850fe500b6770848108663a0c28d8a9306ee3a5464e81a30342002c6748cf50b7e0d4c75a8db300c6371c29084bd195e32e40b68e19075a11b44238cf11a16127c0fa85c919fa0cf440b8e03063600b46938e41017100b66d98c9d0346068467a8521195e32e41d6846d108e33c4685849f0fae1cac6e98585067a386425e8ee108663a0c01685e50bd236ec6e78e4104b102e664e81a3034233a467a8cf11a16127c471872b1ba6002c2df81f50b920c6c12c81951b9e1a1c4308dbb0dee031a016c521195e327426d83ad08da0cfc11680b9005a02fc54240b98a3e145c22683c304ea02642ad85770ace1dec54f80b906e50eb60a58c2882db018c28d84810a2e148428f8e0319fa32bc25e8dc71dc210cc75a8db30b221cac6e98de91092169c25d84bd1b6632740d181a1001633a467a85bf067a342468f81f50b92380c18d85cf19720d4c74182b51c821c842ea87391c72389c70688d71b9e36ec269846d108e205c2f485e5067e08b4542848b01860eb40b685630b75169e69384bb097a371c6d98c9d034606840058ce919ea16fc19e8cfd1a12347c0fa85c900c6380c18d8521195e16443958dd31bd221242e78ee108663a0c75a85a71c0632740d18cb91c4e383446b8dcf1b76086440b884708da175a2d3ce39047a175472087388b230cf464e81a3034233a467a8cfd1a12347c65c87d7102e211c23684d3829630a2240c06306a60f5c27481bf0902213447085850fe60de42458a8489032a3c031835309d20f5c0df8275109a0264542879101062a1c17d870a87f331043798c3e85871e643cd8aa081db2a1c54480ed09a509de0a5846c84cf374c12dcde91091031e10c833f08e9030e2b3840702f9018e26c8063107d02de20183f90b21018e05b806301862a3c28d852115262a2416182ff0c6a0d62061ca8509ba122c01e85a5016e018c54787910aa2152426f852111120de454488770ee60e9454382c90dde1f2a031ca8f09ba2a143c880b7146e154429f85490b4a166406382c500c6219c36488ef02f605e41628a37151e1e4443386c9079a093c28b851b0a421e1c5498a8912e614940d7825b08162a1c1f6858d0d2620e4001888b09ca1ff431385a70c8d018e5428a8f09ba1e442cc84df018e122c061828500c506be54787050f3e222c43981ae84b728dc1dd87c701160fe446d40b7951e146c5498277127602dc16185330d8e222c2908a8905fe18d40a040b7950a2a3c13b893b0a362a4c1bb8e951dc233f42d28d271d6a39042cc84d909be031c16288cb074a10546e38521195e2a1c4ad8e190b0a380c1338e8304a605e4240856910261abc02387cf04b602da161ca8f0d262a1a133c33d193a068c0d08ce919ea342468f800b0b82238c0cc82c5197212f401e85c90dde0c6c13385cd0e42176c2f08161041e16cc2338ead1d3a133c39c8e391c4a21246f48dd30e96086440b884708da052c61442779dc2146c74a8a9306ee2a146d985a51a4e33f464e81a30342002c063859909ba122c061865f080a09dc2e082371c0600f454787911d6a390426f8dc70a42222425e8a89195e172443b8cb906360e9460a846f08da211c67b873311c61cac6e98de910920b0c4ad8a868587386471285d3150e30a42658121043236ec6e788d71c1a17ec71087390b8a176c2f08161041e16cc2338ead1d3a08fc18c8e351c5a38bc4318401058514de2f98762858705b416186ee80c7122c01e857f009e0b143778a8f06f2097c43b806301120e9412785370f962a1a05bc0b7070622c40a140b7816e0c7c1f448f785861bbc46481ee91972a3c3498a868d2321fc348447599d233c423a88f6848b0b14122806e8767389c71c422d998608b466243ad850a232c3c342858f0e0ecc1d64283850a0a0c36648d991b2330a48ecea50e5e3a9a447ccc30f3a3312422c6150af5170e1e28a848b770aec39885bb04a1153e008800f0a9d06662e18198844b08940cc41f58b8607d211bc22503e905860b08236843f058410f45cb908a172a43fc8451c2521264228e108383070442441a1834221223ebcd370fad211e66788468f9f1f3c54a47cb92b61f2a2aac5551529)) (q (ReplayFast.packedGroup 6 0xe0c0a1809306f5110654281b3007a0b140b98840849b14842d5843915220f7c54a8a37010a2a4c126818b088611040c2863710be0bcc0a3813f01321974135825f0915179e29086be87bf179c58683de85670e5c15945e78a4217522d3c31b0b99161e20a844d0b0a0f0c13a80991179149e1cd848a893b16643d44283872e0e74141448387360a121d3c383074e1e1a22fc8af0cb10b5e40d8526850f2a4439489cb0851082e479820a85070a1c14142b3863e0e4a055ca49015502161a38085150d058e54a87b305ad02ae54889eb0ef102160b184390bf62a542908a8f11721d0415982d90156116c22f830d010902ae0c08a8f152a22e43318a91146e0614288858b0b5609342118a4d0cea016405542b3950a14842fd81630872120c186845f08b62a5454788b90e8214842d5838306cd021616c81810a4216ac042842302860e6c1cc85870afa0acc30d44839a4e12f467e833d152a2a3c45c874119d216f42e086931c823b7c3318a911d0628dc0c2850d0a221ee43dd858b06b2371c2d58db3046e1724126844f06ee26ac40e89cb1c323a541fc8eb51852052c2db81a119ea342468f88e30e56374c6f485cb0d2211946dd8219102e18a40208c14849b2a4c195818b11ba1272042c5210b56123c1c1814300a2093404284f487bb161c1ee4163950e058c542437b90ae1972101ca950f66059e51e850e82c72a3c34985fb152a14841bd87b30b56169c028816702c60c341858717027e0e0c04384c505920adc4008479042e080c2fb41678b4e014402c85210bf62a541bd8a8f0f7616ac45c84fb0cc62a4439d89c7138a114c42b8a4d01560e0c2f3865d0c7a024c04c800102ce050a055c9c5138e2a3c34980a50156175c08d8483127a20d425980f5033d179e34983830cba02740498143030211e416c88011056179a2d3c5210bf62a541bd85ab0f6613ec3318675091e0e0c1cd83990e2e169c31682d90c3918b61c181810286108c04485870afa18b4262461d951e1a4c23c82e705aa200416486f10ae221b22d3ca95151e1a4c45c8a910e7628dc4e389c508a6215c526865d0126097c0c082d90c3a0aac2d3437b951e1a4c2fd8a95117213ec290850f0d56105c51e8a91061a1c5c1bd86f18a420c4c2d5805b8706016c0a140b3811202ca363c6930e151ace13586b28d77012c1c646b384da1c92293c94b0a4d1ab618c88a71c69113e54a88b3089d149e51985268d4301740a14659951e256c34984f885171d44275427d84fa19620e5c6430a7507160e581c4850f0a2c14381428c53088c46f41678c52059c09f44679d6a119a33ac0a501560e3a02dc08900b517ee2fd8b0d068e14842ea46219526160435945fb868e148435f43df868e148435f43db87be0f6c1c445eb8b0a0b8a0cfc9c5138e067a2f3c059097117560d984ea84f71754395827a8baf029405583c08b2b33c42ca8218832f11c446f8197108d174e2c287cc8b232a440bb8367011e11f2189c26b0b21090e70c85e70bf60c64121831287571da43b283aa8b4f27144e38a8f0d260e944aa895d06221e542d345bb8b56108a2d6c955090516ae025839d091d07160e2813e8b4f27a4293459182ee0d9a2a6c0af070514a63d988110a5114b645c8a8e8a1f143c5a8850c8a531ffc59488048a07346c3eb423984720b8a133c72b04cd09ee6e9827a8a03189c2b544d39bd2172a10ec21d03e5132e2d2875d15291206162806e88ff1d540738a8e869305e436d427f869209fa232cdc7097a23e21dcc2a90f4611fa1d6ca3710a10d0e16286ac85db36ec4544259807e1792107ca871852132a0b0c161041d08ee42d85f882db00b45488433107d05463eb819881ab0794274402d805a2a3a05bc3fd016d030e4f189c50a5100b6290802c80a72a2441c88a2805b00b4544851b00a62a4c49d8635150e0bfc34983610a65014e12c8a850a362a4c544802d00c6014c4338a3703b224ec43c87c70686150c54386931072139432681aa80a7018c0168a8504b2147c28b85851c320cf4162851b1d6a32740d18caf1972219c77082ed1c06014c20b856703b205441d6846d108e30a47208ce9195e305401f847519fa05b2029c0630b0a0bb40168a8515fe147c28b82c50a362a4c544893b10ce148c280855b0872113426d827500622a1c0fe86ef0afe030c127808b011207642a28a41148611944aa895d04761e8402980d51109014e5448a8710721a4c35486a3028601641c38053000a0ff439b881f013a141437a83b888cb2a1c34984f886fb1d2c6e94343858a0f344b98a370b0a1c6c12588c702f605e41368525139a1214313800307060c7c1a1837d07da154c13a81bf03550ee6378814484f737a433a425980c600b45428aff0a3e145c28d8a891276219c2918a8712b61a4c41c825907720cdc0458417118e030a12cca930a9a23d439b86a10551030e162803d01860a141ba8241880a1e1a0d7c93b035d08ee1888aa113c614b210fc5ad0c4d071e0db8852832b06dc0e3416d9d0632740d181a1197211bc236884719ee33c4685849f001616fc3eb81991b8e17942f4874b1ba6171c35d831b109238942e987210baa1ce471c85fb0d0e218403286f708c9033e281824a80cb371c6de8dcf097a235a01ac37906fa19fa016c347150a00b454787910b1a2a1a016ca8f006a) (q (ReplayFast.packedGroup 6 0x44c5478a8709562c340ce88391512148435f419d822616943d9864b033a018c546419d8b4a1ecc0898a8f150e124c2558b0d0a150536549832b0a1904c63ab84ec82272a3c3498a86818b06cc3268a888093012454640978c9619241e940698c8e166a033ca890366148402540498002154429f85490b4a2a3c2cc859f161a22e423a8663012a025c184830b152228dc089804907620cdc07f808b118e019c098825100d2031450d8a170f7207c408d83830a46000c28d8a9301b20c8a062c08b118e0944542840505961d243ab850b0afe03143c340698116231c54788b906da1e7c0fd83d5074a14cc27f8069082a2274164850d049605ec2894067918e2a3c45c8a8900ce00f4542406780ce1ee40f8848303f1019e5448a8f1172019c1ab81f90e05019e54481b3151e22e454280f7058a018403380f90c16050c34a81ef033a0532191c32309850b2e547859b150d094601d838283f71a543688a8483f3148408d419d88f2192a098c283118d012654781db127617f4542835b058a012404483b500cf05cc135825080932a14162866d118e03dc0248066824b0ec419b87db0aca049c2b5411388ea198c54788b90b4a0c2c5488a370612025c04a80010aa21524586811303b624ec49e8937024a04c4542803d033a1a4c543419d8f6628dc0ce87570b362a1a098ca89026206cc54287b30d361a540f886990c0628a40fd8331058a0b2a098c1310f6628dc45c8973138a28a4187860f150d04c624b8a92824b1ecc5488a37000215f40fc850b0d7e1ff45448839150d044e2d287b308ea0c2c5488a37012e02543318a8f117200042a88549161a0ec419b863b02262a3c23a85a50f66025c5868a870f921c44544411383e205041d2853301d6105409288ed0ffe1ff41f88113102a1f6c0988917154214542b5897315261ac428d851c83f706344d4849a83f32a4451b857d150a00f426f819d1512125c54989730e7615ac37f860b03f207ec244419d8f6613fc2b786fd09a214d4323819d0c760274213840311ea0faa2beca910d3607c434c86030e4615aa2b7c7b309fe1c5416486ee8a6b1254543451d8caa0f0228ac9c513ba2a4c28d84a4857f0afc128450d95261ac428d81a50286010c38444bf8c760d6224bc51d0d7d11d62a882e688830b141c1805b02e60d9a207c0790cd10f56547893b11720e943538a86871b0c441c5c9e9014d02160428a94866722e43788a94863b16943d642e78896115216cc5b7151232c465c862885ab01640d2405f8656017a165ca85007a1bec32942c1952a22e4286428b813a103a0d8c1b11d4909360438704846f0e2c57f839084432a3445d8634842b0ea417a42118f66231a0b7ca95149e145208bc2c50d5d012e110804b042902ae0b9863903ed029e49e868c80670d1c019408d81562a42042c58305c500ce2fb8033010a10e40b18a8e810b17dc54a803309f6080c45c8a8e806700cc5434065952a28dc37a40338bee2a5454788b9049a021429082c105160b6421c80330ff2167414a85a31086023416c84390bee093429082c1051600cc14f8181152a2a3c45c87f910860a543a687490ea21a4c542893b09f20d640a6841502aa016c27a801f00c902362f38a8480cb0144053403385b217dc12682c10e923ad43a78751151e1a4c54a80851a4e01943dd82f30cea2a1419e8ce90b7a33f42e08db3046e12f46e385c90a4216ac6588a8f0916149c1cc8397070618b4614814b0b6e068465c8cf50c521ccc40b88e304321cac6dd87c308ca172c0468497006613d404380990cba15f416a861e811b122c1cc85270a4216ac1cb862d05ce0e0c2168e9508722a5454788b91c823b7c2c683a5022e10544ad8e19011a105c51b84411d0a0b2c0b78690811b1444364858b098a0b2c04640659a4e2a3c349864b058209341ea84bd0bee2a5412682d9085a2a4c21c841b149e386454788b90d563a142868a331496293434982c11666188c19e8ce90b7a33f42e08e950e9232c475a874d0ea2390476f8521066624ec27c889f112e0d640a689550d861b5c6e381550e0230a462084f50382052c60a805119ea16dc376882d1c0608546848cb9108e11d42f282110dc21f5c10c88250a6a06643a58dbd00ca0c741c643d59666188c0428a850a4216ac245852707320e5c316438d8b921f0c18d869085b30b043a884be85832a1416c838d087217dc5478693152a22e4290893b09f2139420a86110c560b0216cc24d010a122c29382d88203021c080438d8a421afa16cc39d07320e5c1c682d90c590e3630e862c85ab0b2c262408d8a420acc2d582c107062b7c16a865d0c6e02640a184f500a2202c1c6821507aa1b34046856f05c90b060c082b30b7505be440816f05821a0a385c31300b51c160bc87188deb180c28646f187e622e42f546758f720d6231ec17106cd17ee49d83610b19098e02e82628be323ec2f845f7849a10cc0d984be816702cc0a145e789160a0c1b384c502ee234a220c31309160e741cb805a87bf2a44432881c849b0934543437b85e61432126ca8515220f7c54a8a370a42179c21c8a8f0d2622e428685110f721eec2c583590b5609342fb831f08820dea2fbc3df15222a142f38439151e2a5451b88b90a1a14442c587bb0d261ee41ac824d010a14842d5844106f60e5c3c8811a86f7) (ReplayFast.packedGroup 6 0x2a3c35283610a610eae0b885690c350e86549851b087e12321c4c839150d0dee21e813f04ea0c1e1858306862f160418b434d837e0d3434f4379952a25cc411435b882e15a454688b903dd0d5e54486150f260a6a198c08b1012141a15ec2bd02f90c8e0d9848084f71f5c13d4065952a22fc03242d1807a12d215cc53b011603e20e0c6cb028506be67e8120820b10e433240dd884601cc3bf40db85de148c27640d3952a10cc2d285d8819f0ad415840c3952a18343a040a795260cac2fa405191722a3201ac0dd01b60fe45434031951e22e4069878d087210cc5488a37087e2a4c54788b9035e24ec43380c30a861134225854b0aa600d451481c100621a541e284f9150e10544aa8051001a05540348a8900ce161a028c13f00461be4028860f061e279c053405183b20b14463824b070605ec00180670a4a2164034403188662a4451b8a8f1172154c01883230b2d00c60e08a8f117210cc5488a37087224ec01a843f152606bc4338543089a112c2a58553027e07943518051027e00c40f28a8f05722a1c544869305fe013c0ec80ce80a307c40a084f9082a01443548a89150e20e4168822115220764463824b0cda04140bd87df07da14941fe888281a7034c06882e7150d029e40a80a68647022c31841c1951e24ec45c83530b1a2a1a083c1c1198606840d18c9d15de3312067c107019d06be45c81ae85cf17ec54742d98ba62a5216bc3470a4d0b2e22f8a8e858317ac54a42a38ea611fa142c34708f5030e0618a90850727e428c4251944e2a52027c753009d090e1de82e6846f27c416b406b80d60b620cbc1970ee1087e3a38a948043006c00b86f6803b008400e86f6842b00f430341d388fa074c0f940438726010c1c442118cc61b22107c5b705b201ac65c8caf0a421752104ca4114862a82100c867041107ee1bd8a9483f31b9427341ef8a1e2a520f1c35309d1078654984a515c612820ebca870c2e1a3c20641d3808e1a720d8c1e303c203e20a6c801166e1ff2094c7b3079902ae20a84f8812f28dc160406b91be13dc3b8405d87560a6a027c7b90545012671b831880771ecc38e402f805e2a3201aca1d0f3d00be01a803b152214fc04b803500760cb4586883f015e012429f8a850b2202240a1808703ca012400b806b01562c3401d8a91107e2a3c33185a5069a2a140178179058a0d0c14081f71512013c3a4805c815704fc0438a84812f1c14542405d917217f454386c91422166a025c26b04da0a141d783b7028500ee02e80350a7e16642cf8a870096137404b8a85015600ec00c8017151e18041da40ab951a2a3c45c8a3701be145c44484050cc61b2448d4097950e012c26e84df00ba00d42a8853f0a92025c5478693150a02ac38f8a8d11720e9420a895b025102ae542803d058a02ac02d41298d4e0e1c37c4097950e012c02e8097007a2a1204bca8f0c02137401a853f0b32167c25a836d0506231c22e814302e60d9c542404b8b4a2a3c349805d006a14fc2a48b0d00961694547805d006a01242a8853f0a9216642cf8b0d06a6025c5478353143613b435f850b03ca2a2417582c902522a3451b8a8f11721a4c0bd817302f2075c0e9814d151a2a3c141826d04d217f41b783a50cc6256c0fc80990ad603fc19b814302ca1cbc10a88e6829b08440438a8482531d645424097824a0674544404b809628742c68601068e04a406f8383042211740a1817306ce2a12025ca8f0d260d1c0928a89036604a4544869300960e0c478865d08f2024c04b814281bf005c00c80de82530e5c18f83c101ca2a32092c1310b35047e1d087868227013c11b4105808a0e0a02eca85151e2a3445c85a50aa2012401a8113111a222c09284f9082a14fc1dd808b118e28dc4338b43066e03fc17983530a922c34162871b0e0a23bc54384b112ba017408f815503ca04fc018810512e62a4c0a6832b07fa1a9a082c17b10ce28dc1a98a290fbe149409489eb13c6225444d89e709da07bc290851b1512087c54940cf82f60414067411f85e601a408f8a88824b2a3c3498a8682272a3c0898a8d127616345434113951e22e454640b786a613b201aca8d151e00d446281fb151216943d98a3d0226293c5148981016e2a1a089ca8f03f62a242d287b3161a2a4c28d8a870b360d1c28540b78ae601a201acb0d0b4a167c2cc85490aa2044c54281fb151232bc5468a3d151e22e460a846f0cc61ecc6938e41150e30a4349860f0b621f2441c859b0bc60d1c27f8c9d0c9a0b4440a846d006a083c20a895d12aa07e412881b1016e2a3c1a387b30b36146c28540b79d2a0c8c23785b703421dc467b8cf31a16127c00585bf11c606646e38eb5193a380c51e88b91c32198c6d9803d097a142c037872b0dfa1bbc2e48dd3119219dc18d8de90b9a21247128e390e72091c2ed80b71c32380c25e8dc708de16dc0d08cf719e6342c24f88e31b661cac6e98de91092389440a8a3d1172198c04e858f058e024c05a8cfd0dee0ed418781210402180410c88fb0d7204941658242816f059405b83e6864712fc2fc40b786f217f419b8401016d0b2e2398e8484a32a4c28d850a806b2a3c29784f9074a0d4c300803d0a160db437e86ef006907ee586819c83f302b405286a6833b14841a386be8227044c5468a85151e0d1c3c84113951e044c45c8a8c8227))))) (q (q (q (ReplayFast.packedGroup 6 0x68c0d08c290296065c2488cf70e6607d20c7c18b031d127e54a85b1007a0d1c0dd834915220dac546449b861a122a242cc9d090a16dc0d0800b093632740198a8c8937027c67b85bf0e6607d2248c00b19ee16fa242c14b18510c86549842d0641094620b856904a110c645c8a8e885f1d4c24a44278eae06aa1b3ca870d262a3a047c08f06cd074e1fb81d2881b17cc3b04389951215d41c443f7815e11da1e6c02f040503e6542803d08ea03e21d1c01f002e0adc1c18089098904463fd84e4821f043c0888428810b2a542b4842f010907e62d281f8859f212c6e385ec82fb101c167817c871b074419c436b8682025a197c2c507990bf627a81aa85f71cf431042ef952a058c5a8874485c70b1c54a41919526060c2578190854b2a444f5828681d703ac074829a854338b44888e2e85270d1c29542659b8e12f42e4426384660fda113c569058106e641c8a510371083e28b84ea837327e442e40d1951a03440b6411982e60d9a06ec3a3023d034633183b081972a3421885390cc60eb205fc2f300d1028e0f284ea813f2a2465784f7066d024e39988e280fb2a4437781ed090a203a039c413161a0b8a038c391161a0672032ca3708462a42011c2a500461e22012c6b50bc9008e0118a95150a02fc05e83c280472a3c5468439004610345488097089611341e28a8480470bec038829d05261034150802500462a4c0498a91068e01940398a85082a013401e8215078a0c94051809f06de0dac33f87b50b16152c5468927065d01960498db319fa06e42db81a100161ecc19e85c119d233d46848d1f03ea01941798147081a2a4403e85230ff20d1c3fa84bd00462a4c1bb8e951d0601c470c829d054a148475a820f1512138c40b87d70e56123454280bd1c822a1c61483c30c2e3b7c6e382ef1ba609ac6f481530b961a4433585e90bca00fa049c40d15222a3c21c8a85017e02f41e18093012e2a32049c2fb0f761ee41ac8a8c80cb2a3c03e8521151201943a485230872008c549840d152200944668a8d146e0f7c42f8185138e2714543883912aa257454284d70f2a0e3405f80bd01fe0bf41e189a90dbd0196546840d152228dc45f849b117e1034548885f146e01f41508071053a0a4c0398aff0196034421c80231526009420a80930ff201942a98263005a097c54780ad0bfa037421380ff0921024e5438a8f00fa14841508a8900461034149829d05f620e42908aff0002148c21c8227117e2a4442f8a3700e62a24549809d012603b412f85fd0a6603fc08c862704ca15ac0a2817b000a109a113c227078a2a1224dc4390b16152c1284491800605ec2804447868e16aa131c0930a96154c131407d854a0d1c3f14055802a004454a844704f1008e01182a1054a0d1c28d84e6804701f4038832b004a10542488055004501f61a3851b00fa0a8415284e6807725cc01d432195260c8425681e0891b171c6e38dd2891311bc236448381ce00b210cc7ab043102b605280ad07e10cde65c88de85df190417742b9951a0cdc0ed82b888ff0fcc2c6447b8cba20a222fca4f116628a222cc2d305ba2a7a221c775152110f629187e287cb1d5c02b41f3837e015a0f3cd091a3d077e35a88aa80fb01c45498025082a0cac2c480550047110c3a184fd00460692012c025152a01f4226844b078a2a120d7ccc3198a1e843d38aa080fb0a943c44025835e0f943dc81f307ca1eec2068a9100e22a143f28a9312e601f45438839035e0a9415082fb05e6075c30b80f503be198422c8025152625cc5098a0f01b2079a012c4f90a5e079c0f18a8d004a28dc1ef43e5950a1f9454980bd017e2a3c2068a91054a1e241e183b7151907ce06581190ed901f6152807c835f06bc1528a93068e1b520d7ca85017e07cc05e83c3152a390403887e5150e0f9441c8c29029616dc0d0800b1d6a10e470c840d1d062a4415282a1087a36cc22f8ce919ea16fc012874910620d1c275852304ca12f4290820f06ae1ccc0fa8dc70b922a34701831b07be0dc42e683f90e4200fc0d7447588ea2a3a012ca8f017e02f41e18a9505420bec10a83c5004a027c32f8475951a180445c83a488bf02fc05e83c3151e10e40b18a8c887b2a1405f81f3017a0f0c54a8a8f05f613e445c8a8c884f01cc45043e5854a01f61c88a8880e701f4039821687ab0d1c3f543918a420d1c2ea4317868e1f8a181c411153d09ee18b8a9484cb272c39b830283e70a943c4419f950e189c0cf884e835f3b7c0d7827a80e301c4152878880fb01f404081f284bb0c145444071854a0d1c03885210ba901c60388a93054a0a84585834709d501c621e840d152209742068071084e112c1e28a8484bb09742a5844f1519097654482fb068e0f5421c829d05262a1c41c825d089611341e28a8484bb2a3c4628a8712b6087c132825d082e1184135809d04be12e402c83e107ca0e4221eca95089611342e144279522113c54643d587aa1ecc54a844d0896170a1eaca85017e02f454783c308722a540b788c507a902860bc8046804b0284012813e884705e4472440d881a10d421b83c5150910361a382a1054a13a2201c61b03a5033661f8153019a19b20b4c1691079100629184f087fb0c841e043eb998a330c6888d1310761fa425443d58c4a2a4a1e9c6450b350ede45c86aa868310e44b98340875f) (ReplayFast.packedGroup 6 0x1034546410186a614c206dc1cd0eae2a2202fc58100bd027e183809f193902866578486805312146e38dce80372a3c349875a800f06445768295020202840c88aed004604441a381010d520e7400d8019002e169454684cb004e080c14f82950b3a168c0198a890e922a1454380390e4a122c41c8405061600a427a813f085605c40c680db00b2123c291851707121e1c0c78797000d04065428027151e06442d28a95151a132c1018111068e070c14f829515da04741d1842302020e0c0a184630066105c1ad808b010e2a243fa87f9042e06340bf81d103b624dc49e81d500b22a1c2a78617039e04fa0eac34701b617fc21c83b883a314cc25b82f3028e03a427a80da839f000417941c38ff60d6c0808a8482232a1401381910b4a2a5454684cb04062a3c49d811106b60a5457681790e0a070c0338047050200dc54388390e9207dc349858d03aa08c427c876f0536013c367823b06c1070e0c885a5151a132c0138203152a2a3c49d811106b616a40f7859d0b460e0c18f80dd03861364270811b0d262a1a0e1c17903a218620c8c191151e070c0f48013039e0bf20f4c1870f66009c0f482ef1519070e0c88187151e008c2108a85002200340e18a890b622a1a0f4c4330b0a21d20e4c90b0d1104761cb849a82030e8c15b831300b6097c24d4029950a0adc0438101098a00a408e848e8323008c54282b70392009c0c383210376221c1128a8708f20b4c16e834703222a3c3498a8d1172041454487491276044411b84f90fce0d6c4aa841b049a17fc26682fc832300f435e81910ae207a422d8664832300f40c88887056e0af40be870b00ef101403b4321807a0d22112c1bb056a0ac20f4c6cd06dd074620b8a370b52153433d4191872e0c341b74133951220e43a484d6810b07443544027868e009c54a8a93065610b40f48133078e146c053858903220894549845d150e2a3c3498415004e0c845a183a50aba0212112c25f071e01143ee822508d201ca22eca93065610b40f48133078e146c0214321951e1a4c0728a8c804f2a1c547834706422a4c28d8589065610b40f48133078e06443498043082a02ac1d2860104be0db4013848e864322e45464133952616240998a890a360c8400b8a8f150e12ac41c8693068e0f94400886f0592118c22e44ab9526127e216851b068e1b8a1ccc39908160e4a24bc2b3028509ee218855d04f5040654282b70201012e025870c860f0c1c46f88470efa12220e1c1c3056e18fa248c9cb0c4e0aa4321813088130d9c3b942bd87460adc15e83130bce097c186836d00721c2a1dcc3a304a20c4c12f849b0e490bc641286f71169087e178821e8753088c46f43a7844622d21c6c9a7135215d20f4ca930a36078203dc04d00f601ba098ca8d149214ea079c90505860ee2064c3470872125c5438a8f026218bc28d80c903d203cc21c8125151104c621c897512ee25cc0648a87135a146c4d9813080a72a243aa805282632a5454786a5071a0d1c54680e501d204c21c6c6cf068e04c20f4c973152a10e42d2851b0b02102454a85a5077e0ef437284ee81930324547411f80460ac208ac11f07520e0a064c0c9135a26cc1c68a8d00662a1c544874910721c3c3b58574819325cc54a843912ee2a341c6897503e20d1c28d89b3135a124454380c9152a10540d28059026103261d380c90b1e22ec27c83a50ac224f42858497112204c454481e916360bac08a8574892310e44bb8a8d12ea07c41a3851b136626b4072850b092e12445434115822a20ba1d3c51b12e62a544d989ad087218bc07481318f8a06cc544883902620c5208fc11f074d124654486e71072209a1c6c973152a146c21c85a5068e2a54273838d039e09e219ac33f0e650c3e3aa886e831f2a7c3c38334827333f419e81359a0a140a099c18f152500ee09b8135026604e4187803a891b22e454a85690665052e0a588df108e1df413b4487894232e4423809f193a09da049c5bd01250dae1b58a948083128402044859bd62122238cdeb10fd11be6f585ca88db1d2c24643b78e9637521bdc72b09190d7e3958dd4820f041c67a4345820e33da0d0c1a119e90cfe0d08cf680170684005433186be33ca183c46f08e10b1e23785b68297052c238423b81920cc2112c2e106f5025e04b8a9483270d1418341878fe22a520b1c3b7152901ce54a8585077e01ca0a8c05908f212ca090c479013a1412035c073152900fe01f816300e22a5201fc46f0b6e06846578cb900d612440908193150e30a4544883908de32bc0cb8db3007e1b1401a88d9067e11b464e865b0f621ebc3e987d5030e2a3a090c48502a233f40904187951a061c073823b0281064e5478693150d058e54782250872058c0c98a89151e0d1c3d981b300e20dac5464163952210cc0b18a8c844b064c0ce8a888327064c11287490a522a1a112c2250ee211ba112cc9d034606840c98d270922089425588e28327064c54381971b660b1c2d28a8d0996235416d82e6812716fc04942c7868e2a3c54381971b661eb43d9849f00622a320c9ca87032e36cc54782c7030e2a3c1a3843903760c7427681930a361edc4678a93090e07ba163c347007a06ec1a083491521064e21c82c71526064a049c093044912ae67b87328943052c2db448599ee33cc3de41e799fa0cf40f34197890a)) (q (ReplayFast.packedGroup 6 0x386433983a90d0e218471086f7083d02a6245866301fd02364be82da80ab00f408e830d0385010654a85a500820d1c36a4041952a010429183d480832a4c0288a89152a01545438839151e1a4c01e81bb057607b40bd8a8d0922292404684390866112c22683c507aa0104457895b037205b433184430ad60ae4483819f02560e92020c051151e124402a803d03760aec03d83fb152a2a1c549808d151a07b40bd829707aa0d1c54482ff10721a4c5248585015201445478a95151a124402a82bb03762a4c04684bd007e2a1c54483d51b8e172470c807b087210cc74182ff185232745248e031c821d5407384830cc6035c60a846b02a6169c02083a70ce6096c3fb8db304420b9a054c13102b2190c12f85fd01a21574073814700a6185c1e1818d053603d404c82610fa21054054413195121e742bd81bd10a902362d2878880ab2a5402a852307a9015654a84b500a22a2402a8839150d01560288a89092201540468439060a2a54546872d052e2a4c17f8a8f115e1d24543869312b60fd426b82a90c8603d409882d2811b2a542d2878880ab0d1c54a85a5087a001c546834700aa2a4c0468db3092201445448e83152a386425e872d0e9213dc701803f1c8232bc6e385c9055e0a5c543883906620fd41fc83710b4e0e9c339825b0fee30a405082550e6604e43768c14855f2a542d2878880ab2a542d2843f055e146c02a83bf03f1124654a8a910b4a061a1faca890f2621121f1c3bf07c507361fa81cc815302a4350440d899e119c1bb8e970d090a9e15384d0878f05ec3e043219c0600a43448e03081a0ea20e9ca9102f2074c33d421984320c8433c88928767185c14d43a795263a541bb84d283a30ecc0e883c6859f1bb416743219852052c1908a86859f30a454388b5059e0e9a0b3ca951172059a08fc2b50376047a243c43309d105a627a81e502d111be17884bd0d5905c6014831b0e42176c1c7816106f2133c0b8828888d3240c2ef838f08d20582004ca4d001111a61bc84cf08ce10ec34242139c420f1c39c82470dd208fc481821288a30a24267443b890e3a1212ac2950689075612a81d48507256414142ed9b8e38646d9833d19fa19c41768048839319cc1d48e2d1c5e1a1c710891911b2072445240499c321ba402482f10be105c639c867307520bc40b8413182622a321a5c34b1511064e21d83bd0325107e24888a487d711a4260846e835f06bc48a888e867f371c34442f785ee3a54342433188a22c6c27142bd868e13b2109c4cf06be107a053c0a704e905c60b882bd1c4101061638041067e1ccc67e8213066204e41f5850289a71ce412385db06de134c0b044d98d0a119a222cea90889134e14484cf06a112b648e84ad0d0910861638421013d0a5605084a10529119e7578466888b3abc22243899d5a0e221afcead06bd133e7568466876f36f41db436f9d6a0dba1c7ceb5071d128e75a84a28773134c1dc446f88de0ee218dc31b0771133626985ce88d311bc2e7420d88f20834234437386e61aca263c3730e4912d62d284b484bb146c12e4175830605d2231c46315290e9e1d380248987146c3e2428d83ca13b20efcce90d8a0a340ef44b5887e12d2098c85f026112fe24482168083010404f44b5868e13ca256c6870dd112ae28d83e489370cac021433186623412248c1e90d11062e549818b05f5121e22d8e82890b00cc64e425d8a46148412e4471802e007c31b8adf10d50afe13482be86e70d1c186839706e511a602c857880af146c02b4403952210cc41f832d015e05e42b481bb056a100a232ca890f4a131a231ca2d10d10da66e387f68387070c1b441a995120dc415081a885e333a4343886104e20bc20bac26b02e90c6618c8e0c88bb0fa42ef83771d2d116e17b86ea813f0b1c04f4457952a23342c94431868a1cca215c8e902be1262210c223066d107e1a88160881b388425e88a48083088c02043ef8bbe0fa417b8e9487bb3a241ee423f847e17721f4c4cf0bb90f762678e9e878f389c71d43b99c4a17421d4ce251c750e8e2de85c08017002c2df438f9dbe17821c4cedf0b690de676f85b286df3b842f0435f9dc216d21a8cee10b650d26045850684cf124454640f3920203ca10fc21f1529045628f826681bb037408a408586a20212198c3070661010602088de85fb0c6c2e742c38c8e1252028ca8f05860d7c1b78a9306922a4402882fc86df0b0c54a835f952610fc27d4349804e0b0e0388a950f660bbc54642a1883e0a8416186968643341419882cf11850c666de8464855736cc2f74225951e22e411283a484e3344c1388d10844b28f41128a4b05550bf654a87b306f2189427d42d38c2e09f211dc34704750b3e00e815281571c1c05542bd859e383214accb907510a063d98a9483d333f40f44139918604e2133c59f07b9098e46b847084070df410140299b7600a20f4c8c303d1095646188d0826b33c409a423b8a421752014c3b70051072645a81c8846f12f41334235915a3ad412a42318046349a113c2271529045e09f81e5022d08962188a28842f33f419e8456840712f412d41f7867a16520f4cd0503ab0cf4338411182220c620e8c4bb1c3238820e7c69310dd07366618cc5045a098c37b41c386a6180429941918a4213c20c7cdbb06bd05fe1f48b0107dd05c66de82348223) (q (ReplayFast.packedGroup 6 0x10e428d82bc80c3088c54484f703760ad42118a90803f2a3c54684cb117222bc2ae8a950b0a2a542bb811f00d6159c6628cc3046608b40f4801d00420b741f681cd08b100161118a8909ee06ec54682b50d020074010803d042a0d1c21181fd152202a41118a8909ee06ec15a8423068e00f40118a8d003a008405d8005151e088c54484f703760d1c15a858b151a08b46628cc30466007c1cb84a900c2105c0328a950b4a104c2ae80a506c605b41ea40a589161c7c05780a50a3e1faa052c407080a162c3c1878705c901861cb8a8f080e10140ed81bb056a108c548834700c22a542d2811f014a219c07f83f30aee1162052c48b0e3e198c05280ff115e0fcc2bb81e907e102ee2b6820b152a07b40cf841700b502a654984b50a362a541a08a370a5a031405486090cbe0b441da86630ada02242b580bb02460ae435b80bd078a1d0c06740a9951a0d1c2968223151213dc0dd82b508462a4451b8341007a07f40548223151213dc0dd82b508462a445468a37068e3314661801f072e018425440a9815215b2067c09503c1031654683470a5a088c54484f703760ad42118a91146e0d0401e81fd0cf21a040ed80a9028a15b41cb806081532a44432887b0ad501862968879015100161118a8909ee06ec1a382b508462a4401e81fd0b162a346628cc300c2007c16884a90206088c54484f7037608542c5834700c200f41cb837506120f1454682b508462a441688867198a330c00f84a9000a08b4119849d0b4a033c54784790bfa0c7401881af04462a2427b81bb042a2a3c1e28a8d056a108c5488867068e120401e858b082e290c209855d0362022c0438545059a03145438059025e1a4c07a41b1998606c20d7c0ff115e0fcc056857703d1040e54a8973146e14b43048878818b03140d7406184462a2427b81bb056a108c10a803d00462a3437b856d0112082c54a85a503da067c20b841300c2040c3c283c484172a444b98a37033d07b621c831c801327e400441e988160c0a0e7c5110b1611c20e4ce03151a09c40e441cb98520b3a0e1c4bd114906e6548825d0b5d06ae5488627050e082c21440f3952610fc079419f851e07f20bbca9100fe05dc23e4135867a33f467484a10342079c09a40f1951a0eec07882e6829b0d1c13941419b6612f40cb85c8826b052c09a40f38436129206bc7490eae1202068c03d03d50316486890f111d030e162803d042a1bbc153857e80df0adc026807b00de00f40b582a6811f15a4126407f80fe023a05ac32d015e20fa020c2890081023626782f708cd01460118051007e2a24543808d151a1ebc3d883610d2602d2046c02300a22a1c3498a89107200fc19d8a8d12760234219814d0f92031440180b505460d841b2863b0fc20342046c03f00462a440288a89150e023454640b5861e201a046c8390d2608840a687c905460b9a031c433107200bc213849280a7074471087390512177c1b7816106a2133c256846680830d7c3428445028100fe547803f152a2a343d982ef004e008c028803f152a2a2454687b305de2a4c3af8a9108ae02340f8834701862a1a01fc04100460144544803d150e2a3c1df83bd03ca00fc0e78749068500fe02083bf077a07947018a8d1c822a3c2ae8a8700461a4c01e8347097a00fc6d98051195e2a246938a911d06292402985510b32167c58681cf061e0a343a987490a36145c0318c9d02b22a4c74a866306ee371c2e4809f091210c447187f704b60bf439085db06de05841a884cf05121ce40e880d7114a256c141827d10e61a241d281e90bfa24f449b8cc3198a1a040cf839f0f4203cc133855680a701045468a911d060efc1de81e51c0639045478a87007a0d1c25e8023007e36cc0288caf1a4e0a4c0d580a3041e2a4c2a985410a3e0ddc614817d014210c4471837b00a62a243a481ce80a7056460a80b500520bf4390805303a20cfc452414780521a2433988a50e7238840a3419f911e06bc0e541478dd2051a0b3c44d07ad056647b88e8828f091c481823f06de051a0a9c90302a50416251810482a7133c34284a31d52041611a81608083010454740c390722a543d9886f085e0c3c06284ab01860d045484041820a2a340208153152a10cc1134153868e014454487b311720f341b38167090e031441c8a8680832a340828a8700762a542c2802300a22a240e787570e920914035403b80461a4c0288a8910722a4452483470f6622e420483cd007616c44b981670c1e1ff416488150eae01bc275817b02da198c2b589c500820c420a3c4cf02830d440b040b5804601446578c9d185209dc0508a891a4e02d209cc37b0862238a082ca93151a008c0288a89068e146c54381390f6622e4312810482732a5421f850b039d049669382550e66238c12d8dc70fed04163d9812481cf386419040c7868e0f4a05accfd0431014e54a83470a563a542ed836f018e0d4426782891c821ce2027c18d069501064aa822480470d1c01180e700821ecc547805115122a3451e88b902ce0f341b382bb007a06ec3f383d5063a10f4082804f05622a445438031016a11e42d8816d07f601ec36d866302f615ac4d4805308ca189c0ac86330c8613440a08601096d013e073804100a22a2416f83c7009d04ae37d84d081cf06ec54980410f662a3c546849f096a0d1c1b58a9081af) (ReplayFast.packedGroup 6 0xea00dc01b09a5054e0e58a8482a305dc54240a981522a520a6c3311511051e2b4835b1529033e0678a84828b024c132413b8276058201fc03f150904ee1bc801b06a1011e0238a948083006c02040538036014a098c01b028d00260048a94825f006c109412d80360dba095c01b06bd04a600d822680e7006c03940bf817e2a52035c01b00d5032e0658a94824f11d454a41238036061a069c01b01a504860948a94823f006c11c411980360b02089c01b05b104161d68a9481ff006c13c40fd8c322a5207dc79f152903e600d855481e30d6454a40ef89aa2a52072c01b0c9d03864c08a9481b3282c54a40c78f762a52061c8b9152902b64b98a94814b260c54a40838f722a52037c839150d01b654a87bb118207ba034c0330645019e0f286bc808f001c5478a91003625cc1b388b902c6114c23187f90fde1fd452680330716011c09e8031150d011e5448a4d152225cc00d8463146e17fc17c838d030a217c0fd8617150d00de01b8069008e0c940f2406384c203bc090405b8d261e54406803080a312f46e38db3067a19c434488a519d2085c17688fb0976242201dc2e1036a0b32018c13b0b5900be548856908660eac0db80828047036c3a4842280372a14546801b15122a3c017834700ce008c01881908047013401982c503660d9c1a38521005e120414281730a86016c03782d10916175c23a401b950e008c00d8755151e1d4c174806d06ce00bc54680a5074a256c01d80f10062031a01dc58500a22a4c011836700361d54547875305d22a3405283a5082a349c0268ce90e9232740d181a100da079c471800b033209946e38cfd068e380c06d80631d0639041bb8e95005e36cc25e8645007a0e443fb8553041613ac657825b090630a405680a104ee15b433381d5007502961a3804d005e17f403785430c89006e0318e83151e013419e8ce9004639040288a9300da25cc1bb83671a4e3a540178cfd014a293c54384b10036256c054849505d636cc1a98a110f76036425e8475032e371c16385c90342079c47187f7151a380c25d823b04b632bc04f84cd0cce1c8433885db0d1222940e8873902a61ba42f988fb01c20b4464e856d097d02965438a8f004601b41b380a9014a12540788023151e014454983670152029424a87bb1b8e01b44b98a17142203641758cfd00c63a0c026833d19d239041bb8d271d2a00bc6d98141097a03942a18a8d1c060a140708caf193a041c0d181e711c61fdc12d80c3072e15b419b86670ce200ec3c540c3868e2a3c41c80a9092a1eec20082eb151a038401e82850456030c2fe848b02f6198c0f580ff026213c2072c34700462a3c1b380a5092a284402680f9151a01bc07240f980462a3c0288a9306ce1254508804d04560bac052806300da19b4389824f02f609b412f80c3151903962fe8211091501be1ce839700dd038641c80330eee1dac3b783b30b71030e1a38a8f0bfa0d1c54784950f760bac4b9848b0cc6110c07f856b076204b4093877703ba27cc1aa865080c72a3c026802300da0d9c01784330ad2109c1898a8d0ebe0d1c51b8a8700c602a4175822b01e204743858017073a131c24586010cc611cc3648712817b08ac23040a5943a1252041ca85058a074a036c06d152200bc1a3848680db2a1c06d8585152210cc542802306ce00bc2b4855f151e2a343af83bd077e01340df81c5027e2a240ab806d0c7a08ac2cd824b14221eec1ac837303361804108407f84be123a011c02f0046047a03dc0bd07c501460178292809b0144542404b8482012a01dcdb31c062a346e3868907d6229439081d10bb61ce414484cf020a3aa4176868480472a341a38a8f11720a4414c829d08f200bc243814d067208ec5488a93151228dc1b38a870046256c32c8a8508be293c23a87f901b200ec5278a8715122a441ab81b90552051432b81d7022500ee026807b007a04aa011ca8f005e0a641a3848715222a1c19c8a93053a2a1401d8023082a16145428347005e0c7418b80310aa6150c04180a50a9e11041c3871f07e1008e148829d150a2a3c543869301f62a3c54280f901121a4c45c84f908ea03841da8299068e00bc011843309d1008e0ad8a8501f2038414c8089151e1a4c45c84f908ea021c061803315121d240458a37068e008c23c807f151e1a4c0728299005e150c0f1407f80fe0e844b9835707be1bcc0a287270a12054416680fd07b2090a07dc475007a03ea089c8ff10e623f207cca8f0d260a4414e80f881072a141e180990105040e1798a94819f014414040c58d12070a05dca9307420bec03285810656103a054c7b9085d02960df86a880df0e0c162811900b501a60f587d90225019628d849a80c31bb460a402d8c0a01a2010ca9102f20fdc33d401f8a42111a002c005150900762b3856303d1001654380050b4a06ec1a383391526007c5468005151e088c54484f7056a06ec3498347003a008c20186790d0200f421181ed033e05142b6831f072e17f408d802d0cc603fa00ec0050b4a088c54484f7056a06ec6628cc30f4e1e84546801f0046100c0308347082e05f410a8a37023e08b4119801d00420b742ad80730e62016c2c2827500de097c38f827f080a1e0c057878705c901865438a8f0d2613e44aa895d041100160308a8d000a007c5478a95037628dc22985111526)))) (q (q (ReplayFast.packedGroup 6 0x2a140a08a8f068e12f4026849d151a0cf467e804b1d0633a472080350516095c20a8c29022a128402f81a10e66199c281818f0336039c39087390252146c032816c806b2a3c135802504da097c1a38a8d00963a0c01a855d00ce2a3c2ae826b004a09b412f826904de12f47018db31b8e1a244528a8502820d1c24e8a8d005e00e40358377009e3a5403985170a3e1e0c1da4073803e32bc1de83bf068e12f47018a8d1c32390403f8045150e30a41e1883903f20434092846b032204ba035ca93087e0cac28d8301008a029a033c383063e019c2fe811a806b09a46e38141068e36cc2c2802f00d600d40398377152602ec224801c80e72a3c0268ce9003e32bc08381e704d6386425e8e031b8e1a244528e21151a0cf467e8e41150e20e4086846b0b4e1ba43908c2900be199c28183210085019e18f826b04da097c134826f150a127428b851f03d21e1c0bf80c102b9013e1a3832b0a36019408d841103b61b4a021c739025900d62c28165068e2a141c1871e804b0d1c0258025009e010c547804b004a013c2ae80ab185201c401a4043951e0134674802f1526371c5428a8d0b0a106403580e5087208ec657810703ce33f419e83a3150e30a441c805f0cce140c0cc8265008619c40028d27046209dc0dd807b01f21a8c64e80590e9208043b3829a80872a3c0268ce9195e041c0f3833d19fa2a34614805f0cce140c5438a85058a112c21c8a93005e219c7018e831c32390410181910e4204a439c867302a638b471786870632244c48c803d0086148c26d813300f9010e547804d150a0f540518d27010e0bc4197827708d60a9464e4035951e0efc1de81e5041e33f40268ce9067a0e8c25081a1151a017c39986670a0606641328dc71c063a0c5428e191c8232bc0338cfd151e0134674833d074612840d08a8d00be1ccc3338503033209940178a93150e20e41de83bf1b8e380c7418a851c3239043a489eb06ae010c2d3872102521ce433982030ce2242c693823101aa10e42a083c3010a06ac01a825880cf327413b80050406064439081290e7219cc24e80a3007a147c0ac40439c5a01d41b883c900861e3c0de404f887e146c1a384f0804b30a4586819d150e2a3c2d28d27009a33a416381a103ce238c67e833d07460664546804f00be05f42368e0300963a0c5428e191c82371c10181910e4204a439c81530ce60c647168e2f10c220944898329004a305202fc0a1090a052a027ca8f151a24ec2c2832b150e017c1df809900e602e436e81610202223444e804e80bf012c5478a8d032a169449d8a870a360cac586802f10ce13f4040800100220ef422a8113082e017c45d82c300ce10540b083af113a042a033c35d0725017e547804d151a146c0178867150a13e405581d90bae017c03280668103065427e851b161a0a3203bc3dd08ba103402d404f951e0134546893b150e146c19585a5005e219c2c2804b150a105c29e804f09f202ac08d81d90d4e017c03280b100cf0cbc0a1404f951a22dc45d88330585012e5428a8f009a2a1c04681a30e9208ac409808f024616642cf8067151e034c693804d19d230a425081a1151a023401980a10e66238c6578a870d261d245428e030e1e1dac0bc808f1072048c2cc859f10362034219802f08b615a470c8e41127605f46e381450232009c24682bf04060ef423f829b068e0e94055819103ca02dc16a86c112ba06f474a8c410856012c027406783260d1c033811d010209bc03b408d886615a404683bd02310236547804d150a023c09e8116805f2a3c0268a91150a02340478433005d023654880d31a4e2a3c0268ce9036232bc0838a89013e1ccc47184f70866380c2b484bd185230540a8817d016a085c1db825b1b8e3a147208a8d1522034c6938a8f009a33a40d88caf020e2a243a4809f0e66238c049817d08da380c0c8872109ee30a45438c15086615a4349883902a202d410b8333004e0bac40d880d097a0c640a98739011a031408882cb055502d65488433150a1bb405a8676818b38641ab8a8f009a33a40be8cfd151213dc7208217018a0c646d98e2109f21ba44ae849913ee06a20d8ca8d0065054e0e88a8c809f0c64097404b867a33f44128153182900560c382c5010e093409084c50ae201fc28f804a802700540098a89058a00f40f282ad038e1e5c02740d782f2035a046ce8515220f741f7808d00b5031670c80c50d1214dc23784bd0bdd031667481d5018906be20a81ae82ef10540bb8496835f0cac02141ad85fa13041dc41a3811219f20c3c28104a506060c38181035a08141038818833f00a417e419b84c60faa09dc0890275056e0ad83f883230c6c26082fc830f05cc10e4185950a0ffc54841379d061ce411e81299d2a2a4c5488e8306ee04da017c2c5152200bc09483bd022d04c634488a51c421ba42e289030262177c21d84d900b505f667e81f682f7199c0024177873a1aea0b6c38301ba0ff20b5c95b150d058654784150e0e14c2002c6711216349c00288b482bb10140ae407f868e01fa03bc03d076a01dc0a1415786da0f04093413d858a05ac2d0413b84da092209bc5db08a2016a096c3e907ba133c02d4055872e0152018c137027a00c2067c0cf009a0bba095c13b02560e2202dc13b025a0e3a028c05b151d00fe01f8050809300fc024403b807a) (q (ReplayFast.packedGroup 6 0x12f434480590c2e06b445280bf05c6074400084630e720144123815f13ee05341b8807f185200540f280571d2a11a4374803f1c421bb470c80cd082e087a03fc03d030e0b141a6813f010e09343098121098a15c4202810900fd01b6001806c8127000c0ab40918006011a047c0030149023600181ce8113000c054408580060022040c00302e101f6001846280f7000c1b540798006032a03ac003012d01ce001812680e3000c0b1406b800607ea033c00302dd018e001844e80bf000c0f7405d80060412029c00301f9013e00180fa809b000c2728a948097000c0784045800603ba021c00308a50106001841a8077000c08140398006038201ac00301b100be00180c68053000c061401f800602b200ec0030e7d006e001808280170a04001c00300e22a22001ca8d150a000c005851b087e0d1c2784003951e002c54380030b02146c3498839068e22bc4ad859f074a180400d84b909660e5400e801f151e0d1c1bf85fc803f019415981c1029e022407b401d899201fc1e880890292156200dc49d00160cac2c0851b087e0d1c543800300b20b540d383db07a20f841cb839b073a037408c838504c200740c180910165002e547802f097a01346748c290942068403880a10e66000c25d833d1c0600d46e3800b028200a42818cfd0ccd002e01784bd003e36cc6e38689114a3a0c547804d000633a461484a10342002c050873303ea32bc25d8e411a4e238c09c819f00361c840a98739025100d60018a8f150e22bc3498a8501ae2a3c02685690626000c543895b005e0e9430080bd098d00a600f802f1b66067c720801f005e36cc34488a50052054c39c824701a604a200fca87003e2a3c349401f806a2a1400f8a8d0b4a2a3c01e83470f120f540b3844b007218042fe8613070200ea01cca8f0006256c45783a4803f349c547804d19d22a3400f817c800b371c0024035846230a4547804d19d201c4050817c805f2a34547893b000622bc01783a5151e000c4ad8a86805f2a3c3498a86804b076c49d84c6803f0c1c242809e8037371c10140178cc62222002cdb3046d000e54780030d262a1a001c071151e01346748caf020e079c0128003002e0d1c6d98e03151a0cf467e804b1d062a1c614883900be199c0be8503000a349c13b85a5096a32745498357087a05341b8819706f638642d3802f096a2a4c1bb8e95097a390400d867306d2096a00bca8f009a2a3419e8cfd19d21d2464e8071195e30a402f827702f5000e5478025068e12f46d9804d1c062a3467e804b1d0638646748e411b8e050434480030e92036c64e8071195e30a402f813504ee199c0c780290392066c39c8721098604a2001c025097a2a3c0268db31b8e1a240a08a8d0b0a0cf467e804b1d0633a472080350006005c00f8caf020e079c5438c2900be199c281818f0336039c390873902520e7403783470656146c0d781a7051611ea00bc003151e01342c2803500de386401284bd1c0636cc6e38689114a38845428141151a0cf467e804b1d0600bc6748e41150e30a411584a100be0cd43338503031e066c07387210e72005c1bb83e900722a1c03783471c5a218c03a861508f6027404c83cf01da00cc0c040398dd20f74267812a802f00bc7208e9703160e8417d828900f2063422e8863062a1ba430a887d0081000e547804d00de386401284bd1c0636cc6e38689114a0504546833d19fa012c7418ce91c82013c2918a8f009a161401a806f1c32009425e8e031b66371c34488a51c4205041a38a8d067a33f40258e83005e33a47208377165e27e401c8003002e006400f807f195e2a1c6148059008a041c36c805f03ce199c281818f0336039c390873902520fa421f81af135a016c14584cf04c20f740c486e901fe0a841b885a50fda043a01cc02f06ee386401284bd151e01347018db31b8e1a244528e2102822a3419e8cfd00963a0c6748e4100861e04657810703ce2a1c614861500be00e2021cb2f005e0ddc29180351c32009425e8e031b66371c34488a51c4205041a3804b1d06010c1598e831b8e3864547804d1c061a244528e21005e0ddc5978043151a161419e8cfd19d2390461484a100be068439986670a06063c0cd80e70e421ce409483e9034a109402d820d099e0f74374886300ea060c031404f95263a5c0c583a105f632bc03c8c29020e017c0f386670a06063c014819b01ce1c8439c804f150e0cac291834700963a0c70c802f1c820e740d781a701ea014a027c8630261010e547804d0b0a01bc7018a8d067a33f470c8ce91c82105414584b318521974250805f0e6a068439980398cce01d428185a70dd21c840738042806b00941a38a85093a1614136826f04d209ac12f80350a4601fc02c8067151e0134135826d004a00d4291807f00b2097c134826f097a380c6d98dc70d1222945428141068e12745468585067a33f40258e831c3200bc6748e410072007c0158caf150e30a408388390456017c0f386670a06063c014819b01ce1c8439c8129087e01940d7804f03d203d41f9827b06660b5c029811f0b4a200420b86631d2e032402e81ea80cf0e0c18f82b30a8e0e640f480f3150e0b5c59780af05ea07fc11986d8806b09ac012826d04d209bc1a38a85093a00d402c807f0a2e147c3c181e911320e0c01c83b4806b00946d98dc70d12) (ReplayFast.packedGroup 5 0x1c142c580950136022c00380ab07ce02740168a8680132a140018435069e00040088033004e2a4c0238179058a2a34014801d15120474011830b00a61e44444806b02861a6c003806f0a66200407582290ed60342001ca87150a00cc0138a93151a00740068029002201f40bc82c515121a4c1a380070112000c5428a8d0d2600a4018801d151202143a480090e1e10dc3ca89f70025000e007813f02aa021c126804b098a051c02a80d1070608bc01580030029003e09e8a84801b2a14006800e80232a140138a93151a007401d8087001e2a1401d80271526023c01c81f1087200cc0238017003200f40088a850066005c5468347007e0c2c3c88045150d00461da816b00e5003e0078011022e00245434019811607c45468029127613e40258079009e23ac1a44017950a2a3401480271526023c01c81f1068e00cc0238017082a0e943c88025061600fa00bc0271526007c21c8033008e00845428007006600ec0438a8d004e2a4c01c8347003e10e40238179058a00745448019006e00943a48035150a009c5498a8d0052105c0a386c9009e005a01ac4770cc6015c01a859b150d00864408021007e054454280071a4e386401d8a8d004e2a4c047803903e20d1c00f8e850066380c74a8dc71c8200746578ce9020e105c036804b19fa079c6d98141013e238c01e817d0cde30a404080e3187e0182010ca85151a00a40138a93011e00e40f88347003e10e40128143023a0084026814680772a145468029004e2a4c047803903e200cc0238179058a00745448705098a105c0a3826b00da00ec012804b0c8e14cc02a80e907062a1c41c829b083a001c3b5870e804f010c0134057950a05e416280290e0a04ec01286c8808b2a3401486c680870d1c28d842d03e61b8c0218693150d010e5428033008e2a3401480430a36007454483e50066011c0478039136626b40228839150d01165428a8d0052007402283150aea03a40ba80250a65010e0218025074a105428d80650381010e28d842d00662a34014803f030612bc19384a70b16010c12887be80672a340678026803b2a1400e8a9107fe00cc546401d950a2a1c3498a8d005200741a3852100d2067402b843900e605cc046817680af2a140148a8700ae006c0178069033a10e401e8173011a0b9c1da405780ae06141a381b300f62a3202bc03315190146542852f09f20d4c168404784a62a1201fca85065e021c0b4813e8013000c5448047182a32bc04f83451a4e20e43a4835709ee2a1472082c5151e033c061859b00121a4c387873319d2020c063834719fa05f4078876b11c605147018dc70cce0df41018db30536))) (q (ReplayFast.packedGroup 3 0x41c0f38cfd0842199c281800503221c8421280031852349c0be868b02a61ce403b82890a6e177c47d805b03be0f2c2674007950a380c5438693003600bc02584bd1b8e050401e8db3068e002c720801d195e33a408381e7067a33f40008e8315222a2470c8c29052a199c281800503221c84003851b0656024c1cb839d084a000c693817d0d16039c710873900ee1ba40248e2d1c5e218c030891302b5001e005833d19d2041c0f38cfd052a199c2818e19152604dc07381c90ce209dc69380911939000e14f86d480032a140138a9300662a34014801d151200440018001086a002449d804f00be210c033804100ba) (q (ReplayFast.packedGroup 1 0x166c3714003951a00bc54386930036012c1a380291c8200740008e831522380c003806312b62a4c74b807300a2305406f8dc70282002c19e8caf19d2) (ReplayFast.packedGroup 0 0x547800300022a4400e8a89151a01c403a8a930872146c1a38a870a16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400000040000840000010000000000018000490a00000a4200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400000040000840000010000000000018000490a00000a4200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400000040000840000010000000000018000490a00000a4200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 50, 53, 55, 77, 79, 84, 87, 90, 107, 108, 156, 182, 187, 206, 234, 250] 0x4000400000040000840000010000000000018000490a00000a4200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
