import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a626c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1d239c728e3)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c4768e9)) (.fork (leaf 0x11519b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcf597242)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x4f01e)) (.fork (leaf 0x1da2b45282d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644b889) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc05792f0)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdcdb2362)) (leaf 0x1da374668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a452889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11b806)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235464859)) (.fork (leaf 0x15226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f63cc69873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd65a5348)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x18620c21803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1762744d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc758730c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11718f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ea3945a8a5)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e891) (leaf 0x144858))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe25bd24e)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb355f2bc)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19416825)) (.fork (leaf 0x1722d452895) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd2d9e33a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1dc39867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b899) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdfdb824c)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635469893)) (.fork (leaf 0xe618c29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e460881)) (.fork (leaf 0x1622b4558a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbc5712e0)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15626c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12581a)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1181ed)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c6785f)) (.fork (leaf 0x16228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c62ac51883) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe45c1380)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb155b2b4)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x103145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2744d895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd219431845) (leaf 0xd159b244)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11e88c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134838))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12689c)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc70881)) (.fork (leaf 0x1d22e454889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb956b236)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3746d85b)) (.fork (leaf 0x13623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x120890)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e821) (leaf 0x148689510))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe35bf37c)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1c234466891)) (.fork (leaf 0x1021c437869) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3a472865)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c64859)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63dc79873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd219422825) (leaf 0xd4da2246)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1dc33837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c456831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11f88e)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10d18f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822e45a899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xe0dba24c)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x85)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x114197) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11d80a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf61cc35863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e25c4781f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xdbdb035e)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x114a27)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcd593242)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x116a2b)) (.fork (leaf 0x12e25449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xe65c5250)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee3cc738e3)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62dc59833) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x122894)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235469855)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc157b2f4)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdd5b3364)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1722c454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb8569236)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613425843) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x124898)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc8589310)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x17a2ec568ab)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227448821) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe37a)) (leaf 0x1de37c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x10416f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x110a1f)) (.fork (leaf 0x1161a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1c23646b859)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2e45a895) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x123896)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc4d82302)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e27c4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe05b924c)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x20238460881)) (.fork (leaf 0x1622b45582d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x10d197) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbd5732e4)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1ac32863)) (.fork (leaf 0x16e29c4b837) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdb5af24a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3646b897)) (.fork (leaf 0xf61cc3583b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba1540e815)) (.fork (leaf 0x1762d459833) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd619431823) (leaf 0x121812)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da394668c5)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x112a23)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1288a0)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb255d2b8)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17a2844e895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd1d9c336)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x6a054)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a839) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x143856))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e478881)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xba56d236)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc4b837) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2d459833) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3345686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xca58d240)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe3dc037e)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e234466891)) (.fork (leaf 0x1021c434851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239452865)) (.fork (leaf 0x111195) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23646b859)) (.fork (leaf 0x15224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd5da4246)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43b869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c64869)) (.fork (leaf 0x1762744d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc6d8623e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1121dd)) (.fork (leaf 0x11318f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x146685286))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12781e)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x1da2b45582d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbf57723a)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdc5b1360)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023c4778d1)) (.fork (leaf 0x10f19b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xce595242)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc6250)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc728e3)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x104a07) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x122814)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc32855) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10213d) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdd5b324a)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a452889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb7d68236)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b23544c859)) (.fork (leaf 0x19226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea1942a845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x124818)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43a869) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12222408809)) (.fork (leaf 0x10e1b1) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10e1e9)) (.fork (leaf 0x1b62744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10c15f) (leaf 0xc7d8830e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c237c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e891) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe2dbe24e)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c48851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x10ea1b)) (.fork (leaf 0x1111a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da394718a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11a804)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1c23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x123816)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1dc39837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc4581300)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e635469853)) (.fork (leaf 0x1e61cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45588d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce38c53867)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbcd722e2)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x17e2dc53837) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be27c4d897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12589a)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c69897)) (.fork (leaf 0xf61cc3585b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10210418821) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17627c4d81b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcbd9031e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba354668c5)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee39c6b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x128820)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb1d5c2b6)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ea2d459895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17a2744d88d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21dc39867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722844c889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xdedb624c)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc60881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb9d6c236)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722dc53837) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc9d8c240)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be36c6789f)) (.fork (leaf 0x14224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe3dc024e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234466851)) (.fork (leaf 0x1021c436831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239462865)) (.fork (leaf 0x10e195) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xb5d64234)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b899)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xd55a3246)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b875) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc658523e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x11218f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215429815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a839) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822844e899) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe0dba372)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 6 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x115197) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11d88a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c440871)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdc5b124a)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61ac2d83b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcdd94242)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5388)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2b452825) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb0d5a2b2)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2744d895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd0d9a244)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11e80c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12681c)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c454889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10e1d9)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1be2844f897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e434859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x120810)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1722dc5a8b3)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844e821) (leaf 0x148689288))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe35bf24e)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2d452895) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd45a1246)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b235462855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c456891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11f80e)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe05b9370)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c53867)) (.fork (leaf 0x111197) (leaf 0x125643484))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f636c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb024a)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c69897)) (.fork (leaf 0xf61cc2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x121892)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1a233c668cb)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1458da))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe5dc4250)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c64851)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b235c6a859)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x107147) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2844e895) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xd259d338)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc33837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc357f2fc)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdf5b736c)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e470881)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbbd702de)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2dc53897) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcad8e240)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15629c51883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe45c124e)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb6d66234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c4c859)) (.fork (leaf 0x19224444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda19422825) (leaf 0xd5da4346)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43b859) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c456831) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62744d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc758723e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11518f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d454839) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744c821) (leaf 0x146685508))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12789e)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x4e01c)) (.fork (leaf 0x1da2c45682d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbfd782ee)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e27c4781f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdcdb224a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023c4778b1)) (.fork (leaf 0x11419b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xced96242)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023846c8a1)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1172249c9e9104a21e2248c977091f06a4522448d940627044b58a1a8917291c40288070d361a8c4e089bb14b21b64244c6d708cd121e4e389cb05d9120e4d98aff135d11ae486890f0535119e40488030541119616589e910f1118e2cd8a3e88bb222422e446185a20b4c14c445f88a2219c22ec88d0541116e2cf8a3e80f701ec34d4459811607f222bc11b023a0a7a229c823104e0a6a228ca4d10c609b4433444f86ae112e16482c505310b0615f82c1053d10f67678ede862f0c5c6964431862e34aa215c3171a51109e18b8d26856b0ad4620441d856a30fa20dc2b51879106615a8c3a882b0ad461c42cd859a30ca209c2cd1861101e1668c2e880b0b3461643fb859a30aa16ac2d518290fc616a8c1287bf0b5460843db85aa303a1e3c2d518190efe0058c04876f0c445d643b386222eaa1d1c31117510e561888ba686d30b8c5c542e985d22dea1b3c2e916f10c1e1838b6c863b0c1c5b542db96ba0c7416d8b4e86cb0c745a54363947a14ca1afca3d09ad0a3651d828c810328dc04040579476015a1aec9e912710d5e19e832c868b15c4507871c864f1df44a58790864b044c52043179a420004691430b982e181c60c42e7834a2912172cb83170a0b7e28a8a4685ab30241538c0a859b309c614815b948a056c52442b7982e2a4c60c42b5986a0aac61b40c58ace0314525410397ea2fcc5e38a8d179103f65ee80fd17bd002e0058bef17ba2f7c083800b061a0c445f78103173a2eb45df800b06220b8c5f7810317e22f545eb8bc717922eec5d583251735041e5d88a891765040e5ef8bdd172629ec5ca400b864e040c1888baf061a2e841858b9105d22e0408382b7059a0b5416f82b500163b7476d8b108017002c58f42b5856a2cb216fc2e5166d0b5616f8b44859b0b545aa42b7856e2d92083c2e716e5040e188830d05c60ba41838bc3178a2ec45d98bad173a2e7c5c98b95171a2dec5b6810705b60b345a68b4f16922cf40818b3a820f2d745ab8b59020e0c5a193c311061a0b8c5ec8bdb178e2f2418f8bbf175a2e7c192cb8b170629dc5c2431f97922f1c5d88a8317650c7618e8b3905462cea18ec2cd16790c5e2d88a4086232e8c1548ba4861b0b8c1858b8e85c70c3418882e305b60b345af8b6116b22d345a78b49167a040459d4311860e2dba186c2e916f90c2e185830705ce2dc2185c2e916fd0c1e5b3800316d10ba65ba82a516ed0b9e15b82e316c50ade16a82b716a50b5616f82d516850b7e17282df16690b9617282e71db63b6458742e780162c72172c2b516550b8e15b82db16a10ade16a82b716810b5616f82d516650b7e16f82e31db23b5c58642e380162c6a16fc2b516510b6e15b82cd167d0ade16a82b716610b5616a82db1dae3b5458542db80162c6216ac2b5164d0b3615b8b2f059a0b547698ed1160d0b560058b14859b0ad459142b7856e0b3476a8ed316110b360058b16856f2c9415aca3b1641002e51b8b1280130024560800a8567002455f800a8563002455e800a855f002455d800a855b0024559800a800f0024550800a800b00145348006855700145338006855300145328006800700145318006800300045308002854f000452f8002854b000452e80028547000452d8002854328f451c8a54853f28ec51b8a52853728e451e8a50853328dc51d8a4e852f002c5168008852b28940054293943e002a148c97d00150a264bd800a850f23fc00542778f1e001a139c78d000d09c63c5800684df1e24003426d8f0e001a135c785000d09a63b6800284cb1dac00142638ec6002a12dc7610015095e3af800a844f1d7400542158c52001a109c627000d084631280068407188c00342018c42001a0ffc61f000d07ee30e800683f3186c00341f78c32001a0fac617000d07ce2f8800283e317bc00141ef8bd6000a0f6c54f000d079e2a6800683cb152c00341dd8a92001a0edc547000d06862a280068337150c003418b8a82001a0c4c53f000d061e29e800682ff1404001417589fe000a0b6c4fd000505ae27d800282d313e4001416789ea001a0b2c4f3000d058e278800682c313bc003415f89da001a0aec4eb000d054e2748006827f139c003413d89ca001a09dc4e3000d04e625a8002826f12cc001410d895e000a085c4ad000504162558002820712a40014101894e000a07fc007094a001207dc0070946001207cc0070942001207ac007093e0012077c007093a0012075c00709360012074c00309320002073c003092e0002072c003092a000206fc0030926000206bc00309220002068c003091e0002067c489001102ee2338008816f119400440a188c2002204fc41d0011027614d800481370a640024099852e001204bc293000902561488004812709cc004409184de0022047c16d000902160b4800480eb059c002407182c60012037c161000901b609f800080d704ec000406982720002032c1370001018e050800480c3027c002405f813a001202ec0990009016e0378000809b01b4000402d80ca0012015c063000900a60308004804f017c002402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x235c2a585010e2e1c4c12c87450e9a18b40d784910536056c2cd82a10b9e141422d459b8a86153e4a8895714b1152e51f855701d2149c51f85cf11e6116c0c3852c8a5700940118029021214ac522454993d2066c441452b8b9a292227ec5cd1491127627989aa819f00940118029082e033c0198a43006a00c4015803700060a8c24e84f1022e290c29584fd149113a623387cc89cf31f4649426f8b9e188415084670fa209bc4a1449d804a008c0148417019e045c019802b006e00c4001861f1492290c51f84e9148a188c2e7896512d612744b683e306ee0f944bb840b0ba6175431084e7148a152c4a1815b12ae06bc52c824f11ea153452544e78542139c2a4824f1496166c5258a3f09d213ac4b683e5081612744bb83e306ee153c0fd89428a9306bc0ad85488c4728fc27384eb0b3215642978a4d0a26291a310c5d30baa155230fc02b006600a40128023006200dc20b82a3006a033c30f84fd1491186647588be89fb045c51f8a4309ce17ac29985470a1e13a42758a450a3218643118a4d0a5e15643ca87cd09fa18842cc880502d2174c235829b0c5a292c12784910a92291c159848c8c47144c52346218b0e23bc29e461f804a008c0148417019e045c01880350066290c01b80030a55172e56485ca8a5728fc27484e709d612ec4f485870a562b4c441452b91de14aa30ec9e91076186e4418ad310f9045e08b8a408c3309944bb85ec8c2f0df420483e089cb28fc25d84e50b29079651f81e503b61652067c0cf149118561e98a568c07180c51f460f948a06bc54b848e8a83150452141ef83e207ba306c62d0c1717ec2f946038b4a16c42cc45ef902a17ba2f6c3e1156a0f922dac89714b1162e2d285b108b512ce74482af1d1512865058a2684472a6c1114261833612ca067c417006600d40188029005600dc01180250546128451f8a450bd616d451f8a43148a173427385eb11e6000c2ab80cf152a093c13081ab09fe25dc15d862d0b16061c0b4846b05361e4c3fa87ff0b4a119c2a987b50b11162e5218a3f0aae13fc479862d0a59033e51f8a43148a173427385eb11e606bc247849102b6033c2f685530342153c2c545b59496093c0d7849102b6291c28384aa894300940188a3f0066290c27380230052105c0158037054617ac52285cd11e628fc27588c90942180c5228a3f11a614c452688f108ca16a412e8a95148206ac2ab8977057616d422d46039496093c2d446019496093c27a45f7948a149454a840d035517c672c8e5b12ba257c15045ef8baa2402296c9e90a59153e4b2896b12da0f8c488854e8bdb23242d484a08bd729140ac840903551736520825d023116d62d284ae8b5306bc248815b095614a42d3c1191481167e150877b10d5044e5208a790225166e47a8a5911d60cac2978a4d106626e42c9c9af15e226d2297c32f155e0caa046c08d0a5e29022c8cdb31b91163671082ad1c451616754858484cb099449f45898a66143c49f453f83f6250a20bc53f004a0424011802911de1622147c417051d14fe0188a3f05460094011802b005200cc0848589148629142978a490a36093c29f454f947e154c2ea85d30a9d162e28c85450a8614cc15045899482044c53c8a488b0f20dc41f832a8a2b145475945858a2a3ac22a7c5490a9d0bce1798a4c8b0325244a38a5884b31d3c12c8a4a8acf15642cc455593c6275c52c4553947e1cb42ab85988a9f28fc39685570a9a16640d085d30baa0a8452c89d712ae250a2a6ca0b13c61d3451345498a8624e44ac85488a97150c49c89570a93278c52c45479486191c0ff86448a6714cc521454584de150e49d8b05127d12ee0ee84ba8a8308441008642821300cc5218023005600c451f81090a8112ee25d82a08a1f143c5214541854623cc522852f0a3614fc1278a488a7f14bc28d8a4b0e5a155c3a784ff0c5a13cc29ec9e910f114d62a985028a67084c10186428a632364464832c8a5b13cc43c44bb897609c43e4410994820234084802b004623c4151851a8a5727a443c42f385e22a8c17944bb83ba12ea293c2a108ce1e4c3b987ce8a4b2914206848e8a4339641e48e5a8a3b3a742248e9e8a3729140d7848f081e056c204835d09562c1441e88788a331f2c57b87c88a2f226c52c45159d5a0ac4757450f83ea07dc32145018d121a1c14d44f3907a13ca27fc71515e21c6a27ec80712ca1f32275c4eb147d13ee51f872d0aae165a27cc55f0b2d05fe0bf829a89eb292c0e684a889af232426b41ef83de1912279c83b053506be0d78a4489e325b41b883e289df079410082a089db20144038a5889d7165c56b859489d32364464832e89cf1ce452344e583ce119c150826d0f91138e4ec89e514b113861d68aa3075d12764b6849d156e0f8a26bc8d311b22934163832c897709b415044b591022bf443d44b384ee0a82258ccc9040e332a257c7f715ee1fd224ec96d093912b652186430f9a08442334225844a292a22fc45f149912ae235835c8953088452544a784d20a6a252c841053511a61588468811b0234524422b8456292a251c37706b9128646988d9149a1194196449f8f261dd43e5449d86da0f9a24dc4670ff901fe03f851714990f161d483b1010a0f1414f4499948a056420482e680f701e403d89c71499125e15386770bf217ca24ac6510cae) (ReplayFast.packedGroup 6 0x1a6e4348a4c8d3321945264363811a0d8a308c15b147a184213cc00104f11a564338a4c89ef000c27b4691855a2402347c2a702810bae1758a4c85df0bbc52642f185e2293217ac2f514990dae156836a8d1b0a9403940ed81da28fa079c0f3147d00be151802e835706ac522429d800a0a720b7c2ab02dd107e157841e834f069c52241998332290a0c9c1931485019e0018066832b06545214197832e290a2f9c2a70be509d600382748c93192452146438c86290a325c64b148519163228a428d170acc50d45c98e32292a2e3c69b148d04460888a40821f043c52042298452292a2e2c5c71481140e15285028b87172452044d58b862902266c71b14950f7e2e28a4087471c5452543078e22292a021c043099a290a055c3df01562ff45ff8bf517e6040c1d180ab17fa040c5f98bf517fe175c5208bdf17c62f341838bb1018a2eca1d1ca3f02462f745f18bcd060e041e5d880b9176502ae26a83a317be2f7408383a317ba1a2c26a80ab060e2f3c5da8395096e0b941b3831d0b460d945a38a6d16911a2e1d18bdd09aa28fc5e48bcd01560c1a083cbc7179a041c18340ab976202ac5d946859bc2152c6f1468394961cb401241918322290a340c0c1017a0a6233fc34711860cba33eca4502aa0b9a2a9ca3f0992154a33dca4502a206cc0d7466d9422283c195464194820974027810e8c730dd414c4115822a29022d1c66d16b50e8e1d18be68a3b147475145838a3a3a8226ac3a317d10b961728b86896f19045cb42c39b1e0b0c6c843bf9bc2223c6f143b388960d041994369800a0a7a18fcd0703aa3412188ccd9197a32d2186cd8f10163642171c32b15020cd216ac28305d90b361418a4c80ab015426a8a40856f119c31c82a0856b030c23b822c835b06b45224267938226ec52c42539116221c52c41d7881a0fb20eac1d503ae099c52241d78e9e29020eaca4b04a6292207ec1d703aa0a6207bc2ff111e2932066c2a3096d002e15b867b056a0b341748c2505aa0ecc1b4800b05c60c341888c0517e6301c5d8831f01ee2ecc5d88bf517e62e0c5c280cd0b0628fa07bcb8b173e03f45d98bb117ea2fcc5c98b9501ee168c52040fd975a2e6c5d58bc117aa03f45f5436986d22eec1df810317a10ece1df810307662f545f6800b180d19ee6218c4c856f318462f867b189e0adc628467b85d23084209841d07e3310c62542e987e219ec1d18bed05d20ecc5eb467b98060e8c5f38bdd17be30045fa8a8f17e50e8e1748bd317a20c7c183c2db176d0ba616d836917790b6e1d1867b0cfa0ba4183866d05b519f61728b888cf719045cc466d8cda29045ab84d516b119b65ab805516b119ae68980071a2919a66a580051a99199e3338a411c2a0d6c70b46679c2a23cc70b46659cea0fe473b465f9d7e0acc76043b79d8e002476443b386d22f041db8641061a2e721b4c3b30cbe0b941b4465f8c822e6a172cb83148e2e14172807f147d196652389c50ca3181434d4647948a06dc024848e8c832e4c0468b9483532fcc5fa85e50bbe0a820d2cd891b3a367c6c78d911b062ab46bd4071948a069403881a88c7f0aa414f44c38986193231cc77b0fa518ce46888cd14b118c628686a48c571a8452346298c0a1a821e6ce59079a396a0fec15b011a07f2313c6250db213b2312c6dd0dc2119a310ccc919961b94523461d93562bec4d94205840a2922301c647148516a652085c50b5217de2e882a08bd7030c23d832e8b3b167451f42219496072423d8251044102c60548a4080ab015452240ad815a02c414c45c1870a0e0c14c45ad91e629022d4ca410b8a06242e0453f90c62932295c44306e210e228dc88304c221e2284c5e10bc6296227ec94d1292251c4a582a10bb612962ee8a58882f39644a78e5a84df0ddc1f1425986ee0f820eeca4d0606111414282ea8213292421b842903f9033e664820f199500de2f385e914b100d628485968067196c32b8a588063196432f8a588053210c2524025949618b434387128047105c522852b0212033c0198a43006a00c451f8029005600dc0018023004a0a8c008847b14961cb42ab8a11149217ac2fb840f03ba09644b58965147e1e4c486826f11b223243e08333107e1dc2137c5530c4213f413742598a021c5c12c853f0aa616b42d584ae83bb28fc5218a4508f6292c3968a490bd6103c50885570a3628fc2ab8a430e5a24342c485270b9e116c0ee861c8a37140438b871304b218b414d853f09f6154c0b485ad0a3514fe46988d91192293419985a911de119228ece9d1d3e14744e48a4c8a57009401180290212105c08b4109819e11ec011802b006200cc52181091496033c5088a490a5623cc01b82a3148a17dc20784af0a7e09642db851a8a7f12bc51f8a4b0aae1cb427f87170c5a140429687930c061ed43ff44fd8a7e24e2084c025004600a40848a4509f9188e39687128a97227c44c82a08a57033c0198a43006228fc295872d08f6292a295c52b0a9600ac0198023006e2924299850f0bd6150c207ca450922103c30fca950355152e0188a3f006a033c0198a43005600dc00180230546152c396847b1495152e521854b1491166e2ab8a110433086438b454b948a23cc51f85eb08f6292c2ab85f71422152c2a985cf0a4e140438b82590b561244257454b947e292c2ab8a45119e))) (q (ReplayFast.packedGroup 6 0x1e04490483599921b7c66545f5846e08c452b42398bea17ca09aca47047208cc31585ff148504ce5fa8bf3026604d414f4833840618aa416cdd91bdd20761aa8a409033292c12a84a8902f01443a94271910609c43ff44f584a213d240ac4670ffd204e1a0832c82bf19140af864a90233944730480f81ee0a7a406c667096e145435c83f10b0a10721e0c3c114ad1fc66538cbc8fcb1f3457987ce8fc710241f047db83ea1a823ebc5ff0b8d1f563008a488f8b1174441478b947e13143e6878b02ca2b2c2ce47c38a0e140a2cfca4d08be1174288859e8f8313142e8859c8f7b0fdc1f1479d9482173c29185c483af0fdc0eb479b8a52140a3ccca3f11a613243c8ca3f0a261ce42cb478f881a0f823c6ca4101860944087444993aa1124526478b82ca058435541db8b8e076c3154789947e173c28684628f0f02bc05982988f0b1c943b3871c8ee325dc1f2476f92ee10343fa473b839a1cea3aac4430ea906665218193152206623b6c30715ca1aa23b5c4bf01991da630b8a448ecf18bc316829a8ecb1304066415782ae1a3a284c62d0a111d8e23387fe8ec32414483829a83db2934288869f03da1a523afc3f507c51d76224844313611cee05a873a8eb7252c4a682a085bf0b7c51f475783aa093c354461f948a187c2474755889226b231cc0b30e65097e1b986388493092412f8a568ea700e4059802e8ea3074c0e882988e9f09f413c474b83aa093c18347498e8a1c7c354474782aa1a3a3a1c1b3036e0a7a3a0c44308710b565268449149a112c19e82d48e77093c119822c8e6f0fd41374733807600ba395c5690a050d361a688d514991c8e484890b0535123648486b08567231c159873b09191c861fa83e68e3738ec72747199c76392a20dce311c1a106a38bcde71bf11c566de8dd68e2736f46e847119b2a36aa383cd6b1afd0d9e6b58d84863f0d9c18f46bf999e339235bcccf19d51ad66518cb88cd7328c65f45ef8bde324a1e3c3c718dd19a662a8c6e8ccb0f1c634466398aa31a232fc65f0d6e334232fc6130d6a32ea309c6130cd63292309c5ef0cd232522f7c4150cca31fa20ac3c7082a31aa1e3c3fb078e315a156c8cf055a17ba29ac83d0a0e0a9433c85290a691836153890b0d0e183229dc8f90a75137e47c84de89bb25e426e45a393ea184a29bc9f50a6d147650a87568903284c4b143619426198a041c3610105090e240824285b70b6c35f431d85b62f8c18e865f17f50fee16d83fb0b462f92259c4b30a391aee25986ba8ccf199c35d46f39cae399a378ce551ccd1bb672b8e648dd3395473246e79c6e391a372ce371c891b86702842a8dbb377c6fa46d99bba37d236bcddf1be51b566ee8df28da736cc6e546d19b163682367cd8d1b411b366c68da28d9710646bb431799e20c5a364ccf3062d1b1e6628cda8d8b331c66e46c3993632ba005c00b19151b060058c888d7f2f8c1fd42db8d7e0b6c5dc46bf976a2f3a1dbceb7076d107675a83b688273adc75d43f19d6a3aea055c0ab18e50d960558c70801702ac0058c7485d30d9462c40ab8d7e0fc420e841301560ba461146bf86ca317235ec36518b50ede75c83b68a2b3aac28a451d9d36147235dce990a39160e74b85828d733a542c144b39ce612ca333ce71096512de73684b6886339ac218442b9c2610aa213ce11084d1636707858d0cce386a2c6c58d1c4d106669e8418880f34ec20344059a72101218fcd35063d0c5e681831687b734041ed439599fe0e521b3ccfb06cd1ade65b86b5994219ae648866998f619966338415878e314a1fdcbf906390f1e32f8665082a0fec60d8bf7078d19966218c448cbf2f842d1cbb517950b965a482e4887b2d1c17243b7887a0edc32f8ec4876f0edc766443d887a168c32f8ec28b470edc76544b389663a1c3328e7c896712cc74844b7896e3a143328e7a896f12cc747443188623a0c3328e78886312cc746442b8856199c70f442b8b1a38aa213c4270cce3872213c58d1c51106e20d86671c31106e2c68e248833106420d8d3f1a91106e3348d56883335646b24407880e106469f8d46883319a46aa44079ab2358a202c405080e34fc6a244078cd2354a202cd591ac10c7e18f84051a7e350a202c6691aa10c7e6ac8d5e862f0c5c202831f1a2110163358d1e87b710c41ed831f1a1d0f6e3358d1c872b10ac1ca831f1a190e563358d1a86cf109c1b3831f1a150d9e3358d1886cb0d9420d80ab183e101a1b2cc4318910c7618e8419080a0f6c60e431d9886311a172c395096e0b941b3831d06ca168a2d6ce7f12ee3a022cdc1d50b350506153815502810d6e000879f0ee10b364e289cb138e0b341d840a381460d6c2d640a391520cc2039c2a50146022c039460b81860724128847b04591426153860a89fb251c4a4850909f9128647288f111de02c419940098012128201aca3f0aba00d2251c36d09451536004854c8d4707543aa4327800a0c9a08cca41005a009c08c4599947e1664566845a8d43291c3518acf0d4107be0f78a428227044c08b44ff89fe292a34fc69f148d1a7634e8a468d671a8c523464d8c9a290a176c2ed14991ac60008770855f0abc4c246af85622802356c0050f211216159848481e303c451f45978b2e28fa2cac595147d1aae2cc8a3e8d531c5c52546a78e26292a2a8c2a90aa1) (q (ReplayFast.packedGroup 6 0x8fc51f473d94861cf45234573817215cc52049838f0a291a0f6c1ed148d0b564e382d48ad72084285856a90b311244d245d38f2621621efc5570e8a174c1ef473b88ee1cea3a4c7491495123641d848c8e5719c4285872a8073013c01c438187ae260a114c2291495055e1c081568d2b1a54526476d8eda292a50fc66f0bf218b42f9408180fe0202334c65f0cd1287652080890229286e1288a48943327a44da4a1791e223bc4728a4101860cc250ac9c71361284e1bf83810531120e4e38677090528462fc85c6914f20944f488a6941b27a42414a0987ea0f8a501ce01084d2806028802e93ff032414c45fd8bfa17ca4fec1cd11490de61bc837b05310cde1aa8336818b031c34640b98172031451f4117948204545378116869b0d343724039814a00e24fac9f5077e29324fdcdeb13f324d46fe858c93ef31dc0188c78838f31dc0e38c78824f049c2eb8a4093eb37841828de28267007c00e8bf517e604cc0938a3f1256290238bcd8f155a364220dc717083527c619e8a4c93db292c1838ad90b9127ae09185df147d11262248a4681e303c451f491581320a7a444ca4309922452258ca3f17922222067c0cf0962295a056c00d007602b2451c3f3114508a61148a7f095102b614c80ad005d279e25e80cc8c2b396472d83cd0c2927966648699199527861ec848e92db11ac4b64607911e11a20a5c14b0c0e290a4c1c3d5053e25744c149a5938e26924efcdef1cc23804728842713b724cc72049d9881a0b9a4ebc72912ce1a2a390c40d0e4127562bc8577053527465268281134d272e0878a7d0221272604688789387232c46182f09373292c2bc899a828f291c0a2814714861c942e349a991ca21e24d3ca4d05ea29d417749a5949a0a0c4d2462394961d9c31149a5949a0d2417a499b81be03444cd8a4a85bf1c9c289859680ff01fc16f499b8e4a1d9c35349958ce6271c4db4991828e05145218a470e4a19cc4c2c9c70b8d260e00182a0930301240d7497f938a26da0d5ca45035629bc0d6497d84ba29224bdc8e5110505fe0bf8a4692f3097417349718ae229024b7c90312db27a44db417f8ce6196202ec32500ba043a09bc13704d205fa4b1c30d1b311e6e1a082cb065915ae2b5879a839f073c52445f78b9e17da4acc283090d255e08f812114ad254604e829e929f28fc2ad84629113040c1fd88dd17b9203622588128dc315b431784d30ec91af646788d714b116b60c888e90d610c2e2d6888885d30c2c6328a451486314443382e918da320221ec5ad10190d361a686e0883710f41a6841a886316b4218458d869a163232fc30b0d790c7e1e1831e880b0f0c20242e586160b9432f8cea880f0f0c20346cb87861b2a1b2c30b06c9250618582e8878f0b9418583c681570c2c055466585ca0c2c332493f85ca0c2c32f8ce48bdf0c2c17285ee882b0c2c172841487f70c2c17283fa82070c2c17281028c270c2c1728613197d1b0e00586c28ccf16b433344b38b5a12ca35dc5ad0d7512de2d684b68dcf10f437346e5887a1b92213c34d084d10ae1a68e07085524d621e8e32926710f471a47838aba158414d428591ae1a2a0c8c783050a2932015c1910056065a115ca4b04522a2c1154831949a0a6c41887750a7d1b7e1888c9d194d1a6637186df054103ce4bb83e081e303cc53580f08d2b1a645798694906320bc418829a914f270c4534931812e0a7a03fc07f148d24b6526834105e524ae5fa85d717e5041e5d88bb3020e156c51f49278eb6240c49e492588f60d5a48fca4b122f093c11449158e721912489c2e5061631942f7491187fa242e1f18ab707c924263d0890191ca22fa47fc3fd07cd23f6522824f11f705640d642c38586360c6b38d6e91f316b4729887f0de61aec25b88f38a2a1ae42c288f291d31e4c3cb829a90db1c9452346c191e22394297400b86161b044368c63108a23a4005486d86ca002a422c867189d10f671683771c5d0c2e60b8c19087a0c2c523443d8296290a172c2e510da28fc265843c87870f0c4228a4c869b382c704834d11ef236451f48f39d7a0eda474c2e90155212e52580a704aa212a471c0b510251dce3b986b091bb2fd40918bf291b7013c4758a408adf15ac2b7829a919b09b44414039807200ba3e0ca3f0ba213143e088b795961aaa2eac5d30baa29623e0c7c1147d16a652082a109a216a2023c023008e00ba1f6c40907d91cd651f85d30e6a116a3e5c7cd04d61f2a100c5c704021a7a3ebca470e721f5a45ac03d005d059604e8305053d05860b281610b2922ae1fb83e29153023c14f477d88ce0a843be87d2914f240c4d7484f9012213a452c4550871228e1f78a569143292c12784a884e321e4138888303360a82426c50b1099222672986f3101a21fe7308e630a423924726487198ee071463c469d98ca198a18ec44709090b6e523869d15ba1a7a081c2db02060c72436c43d00860b92435cd6f1b0521a663b865518f1219e63b81bb18f10666521829f0e8600fc0cc48658a520a6a431ca430bfe195432548619c7a393242fc3f10839217612a822490b31dd435848538392072c14c484f898e25b43f2484d8bf20a6a425ca4b04660892424c1f9042a150a423cdb91b81211669782851a610d36704834d1c150f0e69787831a610f061e183c09087220c0cd88789083) (ReplayFast.packedGroup 6 0x2bee1ea83b0841b332466589e5041a082c1b448f99ca223e43798e3d1c72105c57d4b1f9406276c47c4193836a064a58ec4191ca10d7e02a835e845f08bc1164b13884e276a0aec15d0b2d0e064af838095c331445218a4518ca219c589496392c62b8258dcd83162909ce1398828963333b454b4b1799021a6a58acd9915c12c4e33184e6857f37046ea429d857e0a72588caf71cb52c1e6ce86d50c4e0d346e286e91bb22c1a587c4e71951184e5208bdd1256184a185c42b13f20c2a40dc4e70d6916366c78d910b1a206c52c485f90be10c4586c5830b092c2e6b88d82961336645708dc0936f15544db4b0793be10f2581c00503512c066ea89fa95ff33a41ca4afb9cc212dc47941318262295a57cc6e913b62046408843c95ef0f541eb829e847713143e641938476064a399c04f014a1cca51cca390536134c066462583a22b32244c62509111cae14d87118a521caa383c7070e212bce3ba86b095df223434a477f8efe24824e5c9cb1481194652389d30ca11a7e664869f1995286e52581cf143612a20f6c1ed05412b4e1278a48875b0ec41d6844915a52bb652580c310311b6e36d8a5895cf17fc3264ae38bee1662567c0c309e905760ae846295972364462832c950f155c2b28a868ef31de43584831847e247a33cc69f053d16a602a81ae81eb03d42d4467785520a82022c6770cf220c2011c023008928be09e8594922725544ad8a5890531fec56487fe8e3323945174245848a089235cce491c9a1c6221fc6b90b0910ee21d843f14ad0c2e567830a862f20a4567831691f32b3c47c41079596041c489443d959e10f2388c8290e210b960838acb05c91b4e41486d28b2320a42c843c7820e0f1a332c1070cc924fe0838acb127d17be0838acb0bdd040e083810289cf2b2c27346139596041c30946c395961b0a005cacb0016326c6584515959e14522c2cacf0b092b864148dae95bf2b2c64c469b9596325a313c8291b61172e3b18ac90ff517162e585c484d723bc26987f482c3058422e82a104d61a6a244c627091213b2022c045005d2a1e52083550655117e100845e866b0cb4543833495bb0d54061832a95ab0224088403d807a2a4a569c14b0b8d049612581251439053e0a7868e8f3b29042ab88ef0f3a16a2479cacf0d7623ca568cacb020e199427388450bdd1ade35b83948743131c150439d873a0e8417647178e2e35ea567cea513e63a9a414cda5159e36944148da6959f29341658da68623330c1884755888611243aa8b05136120ce2318ac508b520762b98557103a14ba10ac21510651a7e1068a4889df171c277869e959b05143a34acb991a073c64746df996a330436f4ac3825a0442560c02d053d2afe3408a40957b276c728479f8f3e1e8414d46bf8d7e0c7a55dc25f07c529de525847b14ed2ade664820b19952ace5258251018612a253dc1cf15e2292c23f8a7a955b292c23d8a7a95570d540548332882b041c5208bdf11ba1052554c37108e61d7a4f8c83f106e20944f88332954f0dd43404aa59192236419a4a779496030c45044b1820e29045ee892b08290fee08383fb0961041e5d88bb3020e02e45204675995232f453b41cf839e19d45254aa38e7e361a550c34101520cc254fc66f0ce20a6a1fdc3fb020624ac5ef4a9d87fa0f9252fc39519a633a246dc8db13550f6e0a283a880c30bb403082f4872b297c1ca431794be1b14661831719ae1b2c67686d107b6164439f86d51b0e0d346ce86e91b62289c21e431f94be0c7a54bca5f07b51b2652f86c8936b297c18b48db95d626d23fcc69f0b8e165409e84ee80a3015402888db0ff10c2e72484191ca20c2c3798e3d087a38e420b8e609457291c2898a2a952b292c12784a895270304027802e951f292c23a8a7a951b0db4544c3f707cd2a162648a429507271c41289ae950310342f64a7f941e20dc4d542b788ce0adc26387e48d331a645234a7d87fa0f8a53dca4b123e29fc4504a7998ee197463c4a7799aa327435a4a7592722c0449d4a71802e004423047199cba397c20b8e390e31297672c8e5b12be2972537c64d158e192a0a5c14b148d29b6523850b0cf2171a534c0050541021604283b094cf19dc33c829a94cb20fc4d54a638892110c4d94a61948a093c24c45e18bb617842f84a5f99ee08fc67a40ab815631946364a5d9cb20e0472d4a5b948e27142e34a558ac21daa529c47314a30b1c4094a4f88f602d42974a3d85020e9a51dc5571481270e46188cb1386025c17646758cea291a51cc5690ada0a6a51bc1b9036a295a51ac87915f221ea519c8f111ca0cd2518c8b9065928be47888ef0656030c5204a2d88f608b2515ca47138e1ce433b8a10945303f41bc868e944f3714512ce611bb239446f78a0313b5288e52580b50466088e5258223044913d627a8a4a9443155c38e49ff907621e24d2c83f06ad224e1df8dea8a2f224c28b493388ba220a40fc47b0f1d1b163628cc119691b9e52389c503b5068635581a10b2d1b962b986a68b1b363c40f8d90885710ac2c6440588561b921cac39508090d961b28c84815702ac643458d92661b9a20cc9331c85101e2c68de71bfd0f0e20383c3083235e249ac4071ae91cfe2038d728b1b163449a44279c06109a39ec0c713fd156e05c855b148115d605c8575148108fe39e8a470e7e)))) (q (q (ReplayFast.packedGroup 6 0x2ef633987250cb125be2068a888d73271441b896e80972914206804a8b07392471f8e4d0d72398c2c1421583b608541504b93948a10340298b9297770d2c18e4b7d8cbe29146328c6d16f92ee619582e30ab628fa5dbc3fb0cbe31b458b86748327064c521451f896e147a5dac3f70c312ece26489690c9d0cde1a083368337061c0cd8694975f23a43bc493f996a24fa489c9131cb12c8652183f715e22ebc412847d13d22ec41f1488591de148c442419f9482022c5904195832a290a0cec19f03392ec61bb8371135d2ebe4e38a46975b0d641a88a3697570a64549498785021d0a4b0ca4117be23743324035947e234c01a48f786da10241f447079ace1c1a479caf712c121c64c589871285147e35d88f3087e11f41f845038a3e140a1a3c34711ed06fe63b8c79148a21c40df4ba9811a16ec0874ba793d229fa5d2c1cf152a2922025c1b70096187a5d1c8ef0fe90ffe205825f07cd0c761ff831c97430b1c53249899312264c49e4b9b8ae602d427f4b8d9736291c5c6882517152dc63b38b70973f28fc46984c90b292e763ca88c295b711ac56d4b9b88e62a021e5c3cb079e255a042c0850751218e431848e9733243c2f940fd84aa03f2052c0a5005d1cbe2c886d483631d0c0d8468b8e5e1a2a5cbc787065919462858650972b21a453c82a086171d9c0af41a58e7e35bc0d28d8315be2c541854b9384ba19f25c6cb9306ee2e3457889e91506291a5c9c47d081a0f822eccbf50bb22fca5c8c9c70b3d221e4458886971b0dc45c64ae3947e155c396854715c52e3e52385ff0c9608443504b8d881a11f41f04ae3947e1cb45714b8b8ce62e264e38b04970f29040938b6695b727a430e44d58b862b6c26a4b8591a6132428c4b758e5a2dd2510c72d14412dd63c186a6837f06fc14f445984ba1162364c1d5049e1b22468c47d0ebd1a2e468868a910f221c22e84c716e92e0e3408332942b19cc50a41bd837a295a4dfc78706651a2e50289bf0d151b26396855709fd05360a1814d0d912e062908e5c9423097424c466f8cde28421f5c3f907d51cae229872a96ff0fe41f346538be614240a583ae84a7194c1294b7d8d3a2dee4228b1696f304841b54b779cd212da5bac0330c050d4e1a9832e96e714a443c4ad58e4a2a7c353469d8cd21a7434d465b88d61ac211cc609047118ce20683e082cf2b5472c41638cb600cc0b1816704a618ca5b8c6730e4a2cea5b7c90d0ba52c164d88b0513592db6520811b14392cee3538adb0b911b9610f86e48263334c54b412d97ea2fcc0968133167604c25a5c73f16952dae02a84ae96d3236419a8a408ba328fc26285d10d550b7e51f856105bd2d9e096829e833b06741924b65898a1aaa20aca3f179210525b1cd9d0c4d2d860998b108e0f35ec186870696bf0d0c19a433186760d441984b5d88d624e25a1c44b168518661b983e28827281439485c8876f104c1db4275941e1862103c20704e92be66e08e511baa2be25a8cb51148d2d6e1b8847314860fdc1f1413182622fd25acc9d30a212bbe65a82e483db01040f645cb88ce172a288c51115dd18662b8861896af37ac213433781520cda5aac9351b0d2d4e6f6842680e7074c0394b518a261c9c100403797ea00dc5f94b4f818e03242e08a7c883b27a44a143f187e210722bfc4dd0afd0b7e51f88d3097e0b7a5a6c1030cc52d2e6c38b499b3a2b7a5a3cdcd0e252d161638b43867a0cd248bc08b0d190ad648b8a4a81fb03f415a4a299ace28a25a0cddb1bdd1a463fd813b0fc918ce319869094530d9c1868b14936b0aac22b46c9802e004c51440ad8022003c05643c38d920f0a369c9b507851b2e36486ca8a2b26d436544138a2a104a1f8c51507e1189e31386d2964b189c6e34adf8c4e37121b2c36515bd02ae0558ade952f33bc54b469b99061a6a0b0c16114992a1e2b98a86943719cc50d477990461de240ec565103916b607380e90b5918961b683f707d9090611f824083b3073c0ec437b86f61892370c833147d0f7e3cb86e080cf0f7c520405780aa015a01fc03f023a06dc0248066863f2c9418f43d1879e0f4422b4b3f858e2a82461c8c31201253e163834106591f6e0fc87da9227244c72d428b9c921d6c4a74279851609e259ec23f04661a9a49fc93f063d2cee1e883cf053d2c465888e5895ab255472d41279482049c56a4b3999a61ada092c1251481129672c8e5b12b6396c2f885e112aa129233accb50ce92cde6e68dd4966b334c3688cef0b222a5c599c6d50e7e0d34513cd870dd2367421e8627144d0e56163835685cb0b941ca42df85be28fa598c75b12852cbe2a78942965b157c2b1829a9657042c14d46db9992332c31086da9653084c49d4b278c2a0c5a408c6e91021139e273866a964b327449f430b9b8237646ea830a9647299c541430b9bde37ac501830a94d7276c71e8e511c9a398472e8583896e160a0cac19714d60652174c2e90d352c4e6b78b1a83db0d0c15c4045948e1144022820103d92be66f58b1290bf38f425b8e4d0966397428a885e8b0b2fd40968bf28b0712cc21885150b06104c2c283b695230ec454883aa929f17c471c8af882632fcc097c12f026119e62ea88328c7f396472d85f107ae0f5431f427384e6250a254c4a9047e253a105ccc91996082c33c494b9296250a590c25d021d) (q (ReplayFast.packedGroup 6 0x212c12a8be5044a0a8411f854702161dbc2f640fd9482134c3b782591356180452440ed948a239452580b508f61e844f48837174a03b4206825913561f52076c7fd0ffe134c4bb80f31482096440c8075886a26aa015c7a111ca27a441b8a0f0af2242446188c9149a28fc19481d700560ddc03a8a41015229141cb847b103e09544e48121023e0f8c1f083ef07e6102c52b844512f623942bc8a450f420ddc07680551492291412c824f016a23944f4883710f202345f28a4d0f4225dc205826b0ffe29043c689c908ce0d4418a811f055609bc4518c1308ad03b606f80d10ffa1dbc3db83e7019a0fdc60a407580560ddc3d08a0f0af220dc484832911ca037c06880d707be28e42698a430f6e20041fb897707cd00ae3d08a0f0af220dc484832911ca27a406f80d101ae291c33989ab183220dc4f487a1141e15e44618909119228fc5268a470ce6298c5d08c1713560ca447280df01a2035c01588c9147e1e843db810117821ff2015ca390af21e8450788c3106e24244648329148a0a8c4f48a470ce626ac03a8a3f149a075c5318ba101da01e41bc807d0152232c47280df060e0bd413e8299029a0a8c06f83f7167a051407e8bef00550536521897d17de27240a6845681db15e448488c9147e02a446587a11186239406f80d101ae24b44e18c1b147e010c26080ed167a290a60dca39060d30665208a3909a61edc400837108e625dc1f04bc188e62f0260bca4d13a20bfc4bd4307819a133c5228c1703aa09541834c178152272422b82ab0a96220a03aca0f106e27a44818075148d0ca650788370f4223944f480df01a21d9c0858a4514861dbc60b837706e20ca44d54c1787ee0f9a194c673148d075e3d0857900aa305c5218a0f106e24244648a3f1186293446588e5054603343db80430ffa291460c80af0652075a60cca3f141e291c3398b3d01da01e412f896e982f18bc3b24397941e20dc2bc890911921e8446188cb148a2394481837713d20e5c31787650af2042c06f8bef148d0e5e51f8a4d0546290c1fb83e7177625dc206876f0816100c135810b148202a460b8397088e30621cbca4d023a115c14083b107520f6c2258396982f27240ea8c16983311144ab4c17860e291a60ac7671485304e18189d095d32ba42868466982317844894be794861d9c3224bd188120df41f44bcd8ce61c9c3ab4bc1858e0cda04bc097013a0e9a2a6c9750a992efe51f845717820a7a47ac5070dc1153647a854c91f7291420488fa95d32ba43e94bbb948605240d98194976f1aa452281d500a60b9a3b5c7970ed52ea6264872d0b412e6623387fc857723c415d84ae953302345e8457b867a2f321b2c36518ee02ac4a08c51189e2a6463c40b9948202e42bd41dd90ae064417581dd1731221e4438a42926324c451f46538c5a194a0b1c65702c52b8e5718a42970f175c5c342e58bde0b92419c833147d2e761aa88f1095d17be2f78bb68b0717bc2c14b8f971e290a5bacb751495196e073865a969f2a2c5a7486d8f2a11cc19540b191ca02c20bfc86d02fd2c363438b0c942328445224b6f977e2912546c40915192d664108b9c829b003c0a645118a222932209c41314952bce5ac8a4c9047208c57949ad93662bf44d64307860e292a167c2cf17cd08f611e8bba967707545d4468b92d61a2a26ac4d514811b9623e86e4905f2cec5254711905e2dba1a3c8270e21028e1a380a2901f203c6f04b4588e62d1224ec0df01d227a424e401b803600640df4c0f804200740df4c0d949619cc3938b3a98171d0c0ca4bd39496214c450497184ba25c43ab41978bf22f4a015c3af0056065a4dbc267136d230e41088c28a0b14142814c0986e61d7a55dc3f51575301e4818a18980b0aac3424ad593d2220a470ca4b0ece2b52156c89111c20ab2511ca4b08f6288a0ebc25f03ad300e1808a368b8703ec2e14b2b83e22caa5e6ca430e4a0d1c1a08a3f180213243c18bcd0f9928f619f8339146d02c647888ef01620cca3ddc7bb08ce1ed40d0495195ee28f414f480f9bc627d440745c3948217dc15085230b85238e2d586e0915311ec47143998ce627144d9402b805622a21cbc39902920e5c4d3806112a1300652185f911112b7623d8adc97ff29041aa805300b92ff61b683c109c12fee2368484926329341a08079170603c4178806312612e0e526834100f20bb23e0c7c105412ba656287ce87470d545c1420988ae08244ab430787462ba41834bf98ff604043f244638e4e1aac23184c50a1a1d6a5fbc5730aca0cca555c34115552fc60ad82e697df292c507867313722b525f6c673138a26ba5f5c3f517d30dc41f14be780f201ca5f2c8e513d220dc421417f80fe05fa5f1cddb0dba0d343748667076e10fc25b8be19cc239444ed8a0317b72cdc6f846518ca2291a5ecc3f907c516662cc845b0d5601fc1a382ec97af225444e8a5897330bec52b4b81947e23243e04b0d8c5a2e6238dc50b05b5160e5db8afe88632c342c1871b170210c25eaca4717a71c944c24bd191ca14f24e4c9c90b4d2f3e6f689f892ff01fc43685c680eb19cc4bf406f80de01d40d74985930a291a5decbbd148d027e04f8a56979b06842334bcb80aa1fd21adc46b053600a41ad4bc59086119a5e1ca3f03661d0c22b8bc180fa03c20d8c15103612efe0d981510359) (ReplayFast.packedGroup 6 0x2dc64128a1496bb1c9c5234b4789a207ec28d4b3d8a2e1d6a59ac3f704dd212e525847b10952cbe36f8b18910b223444242bd80aa0af42574b1b94821df45e589ca848f062c1b1422f848e08ba3e8c7d114892c1e602880e8b5316a46f046cf86822e5a366c6cd0d9e1c5c6c3466387f6198a3bec05306aa272a11dc46704761df24bcca4502b225e2581c73f0da2361c2c88b0688c713f42314afb98da2c5a1c4c3891cb12bd64bb83e095bb20fc41b8adc95e3240c5d34aeb83ee084c49e4ae586de27f2571c0c31436291a2b3ca3f0bee159a13ac79504e92b3e5678a4a8ca70dc41e483f50ca52b5e6608cd695a735ec1868b1a8cef29e433b4ac38b82207a07ac0eb01e92b0628985a08e631cc4502828481eb03bc07a4ab78bee289a1ddc37712ee0eec4a143bd86ee056c1de893c8e3f04ec3ad45d18d7a17420a7c71f029d1f460a881b30fa115be268856e944f1c9c24f427b84f6290a0a9c1530ffd27960dd87d0933b240c4a54997948613243214847877e211a41cc83916e5238e52386730c551e3e0dd865514851e266f082fb1bc51ade02a897705cd19be64e8aee8c8b2fc42fe45a997ae378a032c0c700ca032412f458b956e0da44f245278b222cca27dc90d0b59127e28686e0873725dc1f4434594861d9c4b486051111099652080491585087e44b86ac843704cc4348b03037d085e0e08a56828f112422189ac80cb087c032878f14890196523821f1156290c0618a4114120f7c05a8a3f09921cb42f6897717b215cc52287e30e6a099410f8bd9115602d451f8735068a29340618a410b16290c1ef86b709f602d451f821f11ae233c10d80c3148222ac5218673148a1f8c2a683df09921cb42f6897717b20f8c10b8573154a23c4293849f02960e6c032839f0c8616642c78147137612bc01885a88a4f02d451f80c314821cf400085350ecd13ee10f80b5147e030c52088ab1486162c1a2821b0ce629141ef84c90e5a03242f6897717b215cc38e86451492052c3a3866f0e7a2a9400088f1053612bc28388e284cb13ec28c85270a0e14cc287826505351cd6521862d18011ade41f82c70a6a1a76235814c8b17087c50488ab148602d451f84c90e5a030c5208bd90ae61c342a38a471802149c522821f0fc61c345ec88ab016a28fc5238c011486030c520869d07be086c1a285ed12ee0324578872d0992151c322814b0cde282c5028573154a233c478849f0186290405a8a3f0e7a000414d84af0a0e162c37087350f8617dc4cb899d165d149e1ef8a3f09921cb43c484fb0ba2141c293829a8d3b087c3c78a44893f1a3c0ad89e9093d19be526844b14921d1c522449f8a6a2d72172c73f144d09ee264864484f309ec13c4005820e327435a83fb0d3a19d452386b705ca1a7c4f28005037d12563378a4684a712541294345816a087c0618a4107c62f6445583f5147e290c39684c9006a234c5c2849f0ef61d9c571414f8e8a0d120a1c143029d27be4f789751285284652387250ca11a960fa8a1083ff07fc10886a494e70a0457d4a1183f218aa4e1c47317a125f60ad815505320a943b3829b08d6125a496ccbd196924265b88a4a91970db41f348c395ca190a148c7f505221ff245fca45009e284211ec46d04791d061638740819702d40658798915b097c4684819947e1e6439c851315ae2e7a400c8250f3629323eac04f1489023e0478ac08fa329140d68a73035d19de4348677037d1e8641b814c8ecb0d644ab43d187a2255a242c23709091c8e3428003101d1c161fc897707d11c0e2108a448c1711ec305880c8caf1c8c4e289ac8c3b0d045df460195ea1f422c3c3f711ed15d6201840b14ad11d61a8833906651086210847506e222aa2b7c8090ff912e65e883e912ee24e221ec9d108ad108623d83f704de1084382870f087a29042ab856d0ad228fc4f48adb14ca22a4526443d88f610f42108a490ae6093c3128e49193a1b0c52383f71c7237dc74987050e1e27a40a685870c3a2994734835506b20d445268db9124a0cb46bd8dcd1152359c19f8771178e0c345ce893907f601540ad865f05ce06bc65a8b7d0cf602ac20181b7036a32b436f8ca7019e203c30a86c50d9632f459a443d92061c143878a47138a26b2210c7050aee15e42358ba6872f0f3c107846886f3112421089b286530a0407b82ea860f1c3438189ac819b12e426780cc84b337046ed86dd069a1ba45f0843c83af195c27b4075839e01d20a6c9e914322bac4d541018bfe195432640fd93f203b65a38dec81af29140ad8ad305cd00ae52288e50056035c45e80fd029a040452587a101da015426981d7081a2f943b14101829a035c45e802b149611ec3d082a301da04042698a4514822bb412a80c3044a08fc5248bd30396097c5da8bd90a8d075e5208a4504aa11ec173815b07c209641de835c829b03f40158a4b11ca11ec3d0810b0bda1fd42068a4481fb00ac525847b12ee17b2076c76b0eca28fc5218a231491035e0158a4b106e2394076847b0f42037c06b88bf0ade041452080fd12ee17b207ec8e5106e22fc2ba8a4b0fea03f41bb881f148903f6525847b13d220dc52288190f1e2e9403a40ed919228fc456802b01da29140158a4b08f6232451f80b5115a1e8447289e9106e2e9407e8a4b0f6a1edc401880908f6232451f80b50f42))) (q (q (ReplayFast.packedGroup 6 0x15a22f9cc6d09ee2c5a2e9cc6506ca0ba42728cdf0da62c642b445b38a6a0a6a2d8c5f90376193a2bcc6c50af1162e58c86d28af32cbc3694569995a1b7a2a4c1030cbd14e66568ca906210fb61be83ec89ef1a7c00d8a790b1513960058cad0d8913763248a4289af1d9c5448a42846708fc119882e894f291c2898984886725dc1f043c99af6360c4b143af88f611f44f643ab9482097458d439f94de290a0c8c977081212aa0b0ca4106aa261a062c36d0346128a039c37113d201cc51f855d0ac203140b084f308d606442b9829b08e62bd4253839e87431f34404846709ca21f40c481870b2909b6239844904da07ec20e82110e0a290c264850e84db262448283f907ee2a142994191948a11cc30b416182c201cc51f855d0ac211ac4f4862d03e22914521847306e20fdc25c416186e2058423983f707c5058627b847300e628fc56c85610aba27a42b98a4302c210cc21280f3032213240cb416180e628fc2ae856108d613dc3438a4304721374526882508e603142b28ad913d215cc5dc8acb11e22b544998371155209b41d0885502c10646343847308d617cc30684ab128a052c32983c9075e0eac26b819115c113de26e8a4d104a01cc51f855d0ac211ac2e9829a89bb15cc0398a3f08e61b042b0856913d201cc51f855d0ac21594062857308e61b04297846b0aae13741b884f689bb0a6c2a488e9090e0d8c1be853901e61374257815306bd15a6296837109ef01cc51f8a4708e60f8c1fc83f71801065e0cb81ee890f11cc41d879306e203cc2538270834707ec20e417592e6255420e416b89da29644b987fe82c3210c526893302c21fdc09d8a2e818b11cc0398a3f150e10cc3198a4480e701cc1b8847301e501ce2bc80c506e211cc4f485730dde208c1fa83f9148a15a45208a8100e607e447888b3167e2934388817507ea29042b984730dde2a040fc88b311e22cfc526868b11be23b41fc8371111a117444584670d22131c019886d0fce0f8427b81230b62013c0d1816b08c105d643e817511d2200424345b1822629220fcc87903f209c20b5c9d507ea0fe41b884730ae62cfc400848711d221b40b5843713221a3a243c84f17f2117414d817510f90e7e48685d30f26293410ac6c104e107e60ba88e880e701cc522864b13d211cc1b880c50ae61bbc41185790ad229041fc85b1042a07d40fb81f9149216cc38086eb0a1e010c5d581d1148e18ac35086b30e8e293403f839f06820b1c243421581fe03bc52289e908e60dc406285730dde208c2bc856914820fe42d882150caa084c49d8409149205640d542158d1a1c04375821508e61da210ac35d0a86264c10182148d1b11cc30b8543040616ca325c9e908e60dc406285730dde29142b48a41000229c44ea82e311e21a345ce45b38c961c9452345698ad223bc47488790b6618ca411c47306e20f8a400c80908ce117446589c7148d1bbe41b88008d1b21e40828175053516c61b8847307ee0f8a1a1c343065d15e62398a4306e20fdc1f144a7928610b60fd835c842325dc3bc40c5921e27a42b980c50422294c5268825132a291a1d0c4af07c604ec1fc851884db0dc457a4211948a0dc423989e9106e2f944bd88bb115e09b45f5821084e3054c138426d921e0dc4239860915ea185c1ae421188ce0f8c1fb83f9094e290c3e6826d074103164f48573141e1c243778a53149a29144d08a0f141628144878687054e0dc423983e307ee0fe45218239110e186c56a887d148223c404681170cda031406d8a9308c100264ba800883a70c9447889c88337052c2f98a4902b6097417340c5866610b419740738af211cc2b9894f05a60b8c4788073149a1a1c52481d309260234346807f018a2d6a039c073054a23a2039c0730ada2904082857908e60b4c1718b9d06e225dc1f0407b948e290c39285ff0d4208443264073854a11ac169894f149a2fec4d186ef104601ec14d88ef14822c840398a4680f72fec37789a3131e0a9423582d3129e293441288230536124c0cd8a4700f629345c68a4480f701ec38485b1164230143fe407b94822c84039c5f900f601cc5244c058472119a5fdc2a508d6253c526882513d2265452349879482014c0cf4579854a15e4235894f149a209450789e9132a291a4a7c94f0ae229041678a48929f11cc2b9894e8b6716cc2d887f48d5b24a43564601948605141ed898703290da6099858506d206a2218ce391c7a21fc25b84b308620eda11dc4670c0208ea570c3f907ee2a1428c49058736251449c83c90761224e38a8892832f0fe41f140c5832e291a043c47308fa2e2a03bc077010e0b240e580c48ceb31941b2800b05d232b43628bc907f62b84654831116320f0c36886271b3a361c49a867515fd196e07484f30cb50d4e23883528fa701942b984fe8ef30fdc1f344a787f20fd43e940ed9b721c54076416d82da129a134c9050ef209a42e9415382a61fd25f7ca3f099206822a4c8f10a5a13cc2a4497990ce2912348c8090d21232e0cd887c80271024465400d80260034225835688232914029841112f12f860608a408103018404082ec97a727a45f648c38892110c2c94649918619225e8c2fd05ee28da5e5c33f17f522de02985248b3b22dc2ce4bc19486037c068896909822f9a5b9c3f108fe0eda34cc0ff0d3118a652387390c51) (ReplayFast.packedGroup 6 0x141c29a8a41066a23641a08596930f293441280ba930b283c2e34279853e09e434048918ae6019435347ed88f620ba2dac8910b691f8664e8ca68fb31f643f647b38fc21fcc3d94881830206ba2e8c4950cd232f227bccb5197a261c37742c396aa0b0a09dc13f027626143a8449594be13dc499445f996a1744524445d9126117a229c5130e4e271c26884d316a2125422e8453110123f66b788fc84372c3c10d8668894b129418b4a2f8b562902513c4d30e55251e09f813b0c05085e6f08de3160e0c0c17d8216895b2c3c256464580aa134c25a84f30c8a25dc20e8947167927e6318875a8b431c9c09e813b0b42130a4f5c8431661278e2688a410e661d4609e875093bf04fc09d864293b31d540a381f309e5275e5ef85bf17b9261634b864c91fb1cfc47e45a18a0e16824adcb9706ea0f8a2e8cc9d0fe226120a1c8d30285059e72c8e5b02ce17c44ad85d093ab3a4c6dc8dc117c6195c71c49cf89e61a724e4c9e91505265620485ec920f396472d8167120e256c35e499380be0bca4c8c833075a2e1c1e7812e931332d465e8a4902621bbc27b8987993a206a4c2c93309ee297a12ccdb904b1130e09f8a430ece130a4bcc47b0ebd13a61a68b5509d1241e48985f10a1a17745d4427b9486181413d48f586e222aa449c13d0276050a418c37112dd13a63748b4909d120063028bb28fdb1fb43d9cd911af62d2a3d8c13d16c91d4609d845a8dd7240c1cc46b18ee22ae41f345fd920e17f2284c9070a11185e2de8a408bc72f7c0818c9d194e32f45238a41000a2ce42c2820c82372904044811b0b4d12363c9848c8b8f20dc2e345e18bf21aca2cac5e10be2178c48942c396920b0c40044e99bb2277c28f44ad997a24ca253c283057103b671c80ed0e2a27e46f88e3d163d11661bb8ba68873337c5228a4310ce0ba4587892d126510c622c8a48884f0bd44d382ef147e01fc46c87270b2d02ee5c88a4c816f02dc05d8a908837290c1fb8bba86f71c9c47a4275881a0f820a1c727158103a639283df092a0a6a073ca3f13d614342ca40df87f223da014c1430f2600a4414847306e203ca007c00f0ea20502014c41b084e1c4452682c70f26050c1b88a45121a11cc0008a470052200c4048711149a110c1638793121a11cc5248ae5039a20ec4f488ef017e210c3d887b3054217fc57584dd1062190a014ca4b00e61c9455484390862003c30b80f309e20dec06f80e701d200a41ad87af04e90dee3678a3f06f6132435885890f5e09b221cca490e222934221843913e6200c4048793121a229441d88ef017e210c3d887b3054217fc57584dc890f2adc51f44318ea22922213ca4308370dc41fb847307c50dee06f80e909e509b65f784e8828711cc52281430e2229344f4890d0c2e1b0424341439482030c525807301522f1c51f8cdf148a00043408bdf0a92224c1b88e39121a11cc6bd8a49196a07441bd8b5d1b9a05040a18a43189e291c64e883b13d2052c1fd8673015639a455486df194e15e42538d67163232f45268db9061a1e4c2d68773058e13243668aa3088616642c88b49114a376472486dd18ca12b44c7826d03521c8c3378def0dd635bc6c18b151b8237546f5858f080a109c38389db0e26394420386f30862106c6fb85c7919219222c7c6bf09ee0c7a256ca430992291c33988e303b6171c2c784ad09e1224e07380e911d21232076c89301d921762398b968eef292c053885c891b1ddc246461788e6185a17ccb630e2e189a178ca4d146e28f417c82f092ab02bc406494f969a206a47ecb4910021c5e38b8d82897f097c5664045948e293428989c7098a12fc022402791fa009c530427b948625a413d494581ca039c3448b74926b0ddc4b7469b88f62a021fdc3fb0d36319433144a191e21284558832e926732743758921996a206a480c8e504e11dfe5c781db05421d6c3bf48bb9bb21b741a68bdb1baa2f8c5018e591cb622ec4af89f90e4637aa47cca4117ba24ac33248cb962e211408148bb883223e245bc4f3029919e633c8a3e8aab099c2aa89b29167141c2ae8596908325a442048af993a24fa44dc65509b9223635a86de8d5f1abc44d88970541131e4b48605098e04fc26e4855853607c452281911539213e5d7829a907319cc239847d0cad040e081869b18ca2d32411c669161e25e462745798d8615e22c5c66b0d6a1b1436f858a8337066c5224645920e19121e3c549078d20066cf8ade8efb367c59246279b3e189a3a3cd9d16491cfe49a8d888d9b1cfc36646ef99aa2a5a375ccd515fd0d961b28caa8da70d94656400b86ca002a055c0ab19551ad60558cac8cd702ac0054107820e19aa337c1070d6919a60838ca887f70fec334465f87f6197a081c1030cd1182e053860a8c9725a43254433951610ca2f7c5ef0cdd03161bb80c486530ca452646a19562185a34fc5ef15dd18ce3198a4a8013278c004469987ea2b82348c9d914891a3e45b8a448d1b11ec57146878efa290232dca27147d194e4e789d68b8b171452040bf81be196a011c0bf00450af64bb82bc8b3b167451f462b91ce20e203ac37700e90aee4bb82ba8a7303bc34c44e599be0fec32f80ab16fa13943698b190c5614e2325c6050eb61e044e989208c931e5448046338ac2266a315cc65148a29045ef88dd15a115a61748c6506ca)) (q (ReplayFast.packedGroup 6 0x110c4fe4017802e2d0a076c0bb01da13445208a710e4e2ed4540821506ea1a0413d84d114820dd434081d500aa1fac251815b11022eac54982c912aa14c43d8427b84f60fdc3b8427b82a61b0210ac0bb07ee0f8a076ca7101761c9c1fb89e901da25944b580df176a2a0410a80bb07ee09ec062877084f702ec1fb83e2842b15ec520821506ee0dd434081ff0ee21b040f3421587ee0f8a0ffc10d0fd61f9c3d3835f1286146c26d883f107a14dc4098bef02870a841b18277096903b605d83f7099229c40ea872700aa0a140768a8111ee050c10a81ff06ee01540ea80ed13d204343f587e70946250c0ad851b035e16c427941ff8c2222240ff83f7176a01540ea84c901da27a410941ff83fe290210ac0bb07ee0f8a109ca810a8e20fc19a41ff8e9a1d142de857b052e05aa0a1c0bb07ee2ed402a872703aa132407689e9153a1d7c19e877106ea0eec251815b110206bc0dd864f0bf228cc41f82c90a362eac30b40ed8bfe193c0dd821303ee183c24789770a8502ee0ea8055148613240768a4d01761bd43cc81430b56290405481230b4e0c9404688f1092502ee0768a4d11a6144c52184c90e4e271c412853f0eea07fc05d813f11260e7c2fc878283ff290c2ff81ff0c9903b652187270a8a03b42b0855d0df61bd410a813f073e17e4279869c842b151409d80ed0dfa337c2ab86f50df615742b0857314e22a046bd8c6513ae290c264830d1b9a152463688cb0e4e0d7c26c8361042a290c73489651c7237dc749869d08d62b6c41f84f31b720d5c2fc82391ace1934342888d0b16095c3308b190da2071455185910c7e2d2436a8dd9069a37bc50189db10223924204836d07d508562a280ed0df615742b0873509e61a720bacb150ef904ee521872704f6271437b810b0c5a27a427989b081db15145388df7150235ec63289d7189e2d3452184c9061a3734005854918da232c36986c503aa1c9c02a813b0dee042c37c862d19be39a44f484f316e226c44d58db9138a0ddc71c875f1ace1454368859102ea085409f8a79161e0c4458c8aa31692376436e834d0516359c4e28e931af61a4c6658c9d09ce297c6b78d83162a370407687070d7e2482145c64317b1085634286d10b2238e436a834d0c5a13cc7348e930d3a2924446850509322c642f88e4905c905d64f484f313560ddc52184c90bfe14cc06f87050d3a212428386b282030404521413b8e4e290c5408175042a09ec71c828b07f227a418b813f09a2133c1cf8a410bf213cc09d82c50a8d04ee18b84cf14861c9c09f839f0bf213cc538817509a229041fc89e907c60cd45d883410275151e1f1877106ea09c434086c0862f2a043938a4309921514538817512ca085413d8e3905160c5c6b383f90a8d15ee3a687450b7a16dc25a85170b6a0a820f3c7ff102a1ed42868ba90313079c0c484b48a8f1a141868a811af6319400589d70a9231b446586d30d8a223436586d11486151473489e914e237dc7498c4f169a37341f1837706e60dd41b68a831c9236e42c886d5069a151c41f844b0ee209c42de8be10d81151e2a4888d1bee1c9c3678bc7043626245518b491bb237bc50189db1022396472d85f112ba2fbc2438b68862f0fe44f480550ebe30243e3833d06ee0dd418b883f089629945d8863905261dc4355827104b61fba18bc6cf066a28bc355428b87f2290c2a28e6913d229c47498a811af631944eb8c4f169a0c34005854918da232c36986c50e4e1fac3d387ab07c6359c1bb837306ea0db454189431b720a2c3c98a43027a16845d485f911990a2e44685470a9222343f38df71b9a1a1428d86d5107e0d343678bc717de086c1458989062e280a2a3c6cb0da2164218bc7d91059085652189e90e4e13240ea80550bfe19343c7821303ee06bc1de857a82eb290c26487270a8e251c39a89e9150228e441f82c5132a168c4ff8a4102ea2ad41ba86810ee208520baca4309921cd439389470a8e28e441f82c5132a168c4ff8a4102ea39245578a490c0609ec71c8a43099215144f487e51b72359c34282571cd229c46fb8e93150235ec63289d7189e2d341868dcd0a9231b446586d30016075402a80f304e223c414a87dd11be1b042f587cd01521a0466f88d7178e0554483821b035e0c5c3108030850b1c9c50289c10509184646788050f99168e4f4810d0fd61f9c474851b0a6a150c1af86110b46136a51cc1750e4e290c26485470e6a29644448a3293ff27a42de89fe8fcb1f9441287dd1789222646c834104d905d63938a430992180c12b888902961cd42a289e904f601541fa875f05060cf41bb837506da28cc41f8a650896164c46182930c7226ec34b83a70b2e05d435e4a3393d229c452c8335146629044ffc5b713fe28e2466c50711d115162a283f906e20f8a3f7c8df04cd15ee4f4870501be24ea2a2ca810e6a151401487828a8b29c45378a81148615ec01485450ece04f4268837b148202a4529454580aa1c9c0ea8a43099227a42998735021613cc5408aa900521d9c29a8505132a0d7c23382a109b61f3c2d188cd0c221fbc2a2457b94861324537873515021c9c0148a391482151c2bd82c714e20cd2299ca430bfe143c29986430f1e183c2478977127528e629a8a3894e315944c24a6f858e290c2648a590e6a0fe45f44a598f2a1e4c39388e90f06) (ReplayFast.packedGroup 6 0x132404989e90e4e015408687930fce23a41f283eb0bda11ac3b3878500120a9c39a82390bf20dcc201840b077613fc3e98a050f4e259432681ff0a36093c41f813d14621b3c0e18339067e1aac52b82b10ba9109e0398a4901262a043938029084e1d9c47a8a42884f13fc1b888ab0126093c5268a81070200a44f48371058e1c9c02a8a430992260c4d083ac87d7290c393879311d217e426143e591d22f6439a43ad8e322f64079853304e10e0647a8a6e86d725dc20687fe86c715944c2436199be091a192c76710010c660e6812e862f271c41289e91716164c1bb88d085df32d425642e58cd2211458742c5828a050214ac37114110a4e5ee8103148224ac258828b8a92223405d88671486313c3348988848f22342c58b19160508b623e847b0d5107ce4f4833d066a1cdc532875f07ea17b44568771077603044f180c50d82146a0d8c3bb07c9066e52082730f3905860db8950828717542e2413b8d4a076c150412f849e019411641198ce6283c35c41118a76091a076c1b1053d02ee58784f6812719cc0164089997a1252038ca410152046a031ca410d02058414c402d805a03b405d847d03aa015403189e916e2293408586f508e211b423d8a711bee0c346e687271492126433d86eb07ee2764038837703e611ac544821109e6141c29a87c308062904044828114e62a442a1809d079e026c0ad81af147a28dc5d68b7913220daa044c08d148207540448319015204445c386e0811329040ea81d31676115c18986e100ba2d9a038c1d500aa292424c810b13d22dc452686eb13b239a471c8e4919be275c2a48c6518da232c4468b190cf6162c6dc8e9314ca236c45b883d0c5a04f40c48c51036e1fcc5a6880f1af61b442c884390daa2d541a68b491bb222ec6f78dc114062c544ed8d831ca235bc3798d670a3e0a0c19e8e6100c22c42016c1d500aa03b403189e9017611f408586f508f6290c34184f313560ddc4d8813b16e229343ae8e691c7231944eb8c4f169a13246dc8cdf08e211b45388df71d260c346e6854918da232c3938a49196a22342c584991632392434e85070a6a1f0c2828a41011a050c016808d14822934238846d03aa1c9c1ec83ef0cfa01c40448319064202a434081110dc209f40978b8705fa109a044c08d1482293423881d503a62cec08c809311e20c4c1a8888300ba228c181829f0502109a016c3e7081a100c6bd86d10b22022418c80a902222f1c3a8802d0436085c31f8cbd0daa12542744089811a2904526847108da07540e98b3b0232024c478831306a2220c02e8a570606109c140808f01120a7a0a1ce491b72293423d8cdf13ae31942a48c6d1196075402a8c7713c206bc2488525161e056c0a881550a8635ec65e86d1092a16445aa8b491176370458a8d831ade359c141833d059a257c4ae8381054201844f1844a811301bc270406383aa01545248499149203b405d847d08f61c9c35385610aba20e43f68a410dca11c423681d500aa27a434e8adb08d622dc41f8a4d06f2018c1fb813d00ba1d0c1408bd105ea0bbc51e807f079e0eb41d383dd0335018e07680bb08fa11ec39386a70ac2157423589ad1376127445b88390fda075402a8a430e6a13244b284970bf208e40ad864d098606bc12b835f038a136426d84df090214dc3ac86a3052a27bc0a182a901f623ca02eca41011201742d3830900c504f60d7848f02b60642076c4730175018e0318992817702ec2c3813d01da1bdc0ea8055017627a45b88db914e237dc74986f919be042c433830d1b9a31944eb854918da232c3698e490dd638e47348a811af60a2c1bb89ab116e127441e862d03e221540c48c510ba606446b38b4d0da201c4587859106222c643d988bb1b822c546c184391add0a2e1fb83e283131a7425581f109e504f605d88f481db02ec0768a4d07ee06240768a4d11a604f20c4c9c906ee0f8a09eca4d0a261c9c4e3882500e61172076ca711bee02ec1868dcd18ca002c4eb854918da232c36986c503aa015407685730aae15842ae86fb0dfa290466f813d06ee20744f4837106da35ec5d08a831d26195c72483571b7239a471c8d670a2a1b442c885ed12ee102c0c880c517720cb40ad8351067e06bc44681b3036a2c643918615166504f605d83f707c503b653880bb0e4e0fdc4f4828b06ee0dc41b9837506da03b41c783930dd62fb41498a05107e1dc44a184fd0d9e196c38f859881db02ec4f4828b06da0dd41b9837714e203b42d585bd0b6e134423284b5027a0fdc3b8413d818a250c13b86cf0cb60a82076ca4905160dcc1ba8a410d0238e405d89e915020fdc538818903aa02ec02a867b05160dcc1ba8a410d0227a41b68a811af639a41bb8371150636e47248e9318ca275c2a48c6d11961b4c43380ed18a22d34587831114e237dc1868dcd00161b1439387eb0bda14bc06284a308160d44391815b035e32d427b81b5036e32f41e186d10b221b541a682c50dfe337c4998b55169237646f78a0313b6204472c83890c7e2c4430a8387027a131408d833f063a16640bc82c917550b160868a831b7237dc433830d0d4e2e8446d88a906ae14c441e8c9d1ace1ec440d87d9041a18fc59c8b1313a906260c483f70ee1062606286c104261d8c1a081890cb50a2e05d83f707c509ee31f8b1102a623c402e4215858e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c53881f31ace06043e1808d1492097473489e91b7239246278103033601c41bb837506e62ec455a88b717561a043b8887103a6146c06e875080e335ec4f480f304e22f7c2a48a49148209746fb89e9061a37346dc8a4d1c9201543f383e311060fbc1f985a30ea202a403889cb03a62974070876501ba0c0c5498de10c160d820cdc55d0ce220f43e1808d0a6a2f7c2a48a490a0a29c46fb830d0e4e23c447688750f1a272c6f18cdf0d520dec1238a050b2906065388df713d2392439380ef0be2066c1fb8181018a1dc20c0c39b10920604359419b996a152433588350d8e39a41868db91486313c434810318ca1ad436f8b4d0d9602ec58786d1154632f42c88b4904b22c546c18d6f1672327440d4181840607d449d413d827a29220a1cc6d119504f6000853514820406000855d012619c402a8727149a2a0441e88f5148613241c089e906e20b1c12e8101133e1db41d6410184ba00042ae8055149a23d4521838114e20dc409e89e9020227a41fc870501f504f62788b4509920b1c3938889066904063938a43099214ca07dc1a30971035e4e289e9107a240c2c940cf89962eaa000c0930e4e00040678673138a27a44818593136620ec5028a0b01ae050c5248001019e240c4f489c50b2620ec1a28727012619cc06b825d0202319400588671cd220fc749830d06c637dc6e68db9149a2a046bd80fb07ee1dc207dc99d128629d448c891d12362cac0fb87d3037603ec62882e912820604492813b098a04f20c0c3570d6a337c2668d670d8a14542ab86d117be16445a686df0daa02ec17781a4828729043ce855710060c9c4a5889710e625cc0a1413d8a62146206bc90313d2015407780f9129a249c20e8609165625dc3c180d70999033e00080cf1499040602a867b0e4503ee3938324819f240c3398a8101f62aa439380cf1232247448d838115d2296a07dc94d019f0dc4014841d04220d12000c673000101de07d848680032924000855717be15243358427148215cc7498a4d15020c346bd8e691c720d8c6fb8dcd1b72392402a825d00ee219c3818cdf02020dd406783f7018a1dc2067c13d06ea0fdc4338a4104ba2f7c2a4866b061a38e46fb8dcd1b72293402a87710946056c0fb82e71102319433d81b9036a102c0178c6d0e4614bc227844b162e0d446b3832d193a1ad419f8ca7019e2c9a09ecc5102061ad4362813d07ee1dc209ec4a302b607dc1738c650cf606d40db840b169a1c8c2978b0f06a20c4458c83c30da2164436a834d027a00f45a1413d9ace2a8c5a48dd91bde280c4ed88111cb20e245888615070e0cfc18e806102f200bc225410180ee0fdc1f140f59cb20e24588838700c101de0008557148209745ef8549084e1584235857313d23a4c0498a4d150235ec73483631bee36e439380551486313c264810300ee00042ab8bdf0a9219ac62781030d6a1b1452184c914820974213856108d615cc4f48e93149a2a041868d7b1cd238e41b18df71b9a36e4724872700aa1c2c387849d116e2994080888d0bf22494632813d0c9a130c6b38b4d038a1a1431f86cb0fc21b444c4852680ef337c0b889ed082601dc50580f506e62ad43b884a3083a056c0fb82e70d820604360833d06ae084c16583eb0a3506066b38181148613241868e391b9a392439388e907d617e434282470c9a071431f41818a8e0dac4c684f308ce12242fc863081eb1c9c4f4856108d6290c2648077148613242b0857315021c9c079835d01e905c6384849d0ecd03d64f486c1032e13cc0fc407794862bac57340019492024c21389e91d2629345408d7b1cd20d8c393800107ee2ed40f381ff06ee01dc26680f500020fdc3b840f589462cac3c9883b0336151a03bc37707ee219c049830d1c7237dc6e68db9149a392402a8065049e3274361807707ee1dc203bc4a3083a056c0fb82e718ca19ec0db840b06ca1c8c360852f0d8a060462882e90dbe01dc45a8753005e359c5e381790d96198c368859101761b54551834d169237646f78a0313b6204472c863f070e0f4c07a8bcb175901de0db806506ea0fdc12f844b10a601dc196812f0e862bdc51e8171050211141d3418180ca05f40c0812f005e214a0ffc3f707c507de02a815b035d079e00083f703ce03143b841e787ee0f8a004c779042211ac0d181908003024c21389e91d26293454083631bee1c9c02a8a430012000452683630012290c264809313d22a043938065020207dc0ff837706e62ad40f38ab50ee1079e0cd86c104260cf40f3888883ff01944f48a8101e607fc16582710d8107fe3af872701261c745058a0515022f6452184c91112285c40a82710ffe14344c6848905b5000666f84cd0d52042c3b38a05141611ac000883b0b5a1dcc46189af03fe290c26489e90bfe2bac32183f9056203143b842b187f227a44828705034507fe3ce825d027a07fc55a854683ff024c3ce89bb13d231946278a4309920c346bd8e391b9a1c9c3af8d6701e609c456488df17be00c44fb8103169a2c3c627894115922f7c08186b50cd639a46dc8a4d1c921b045ec80a90c861a5c349875108b6332c34284a483ef042c386876708d61272080c24f148627a402a853303ee25dc207870501ae04041bb8a1f02161c3445b41f7948617fc4f4810d073e042c3868188821b07dc59440099486) (q (ReplayFast.packedGroup 6 0xb962378324859f15841844107858a041a161c2c303490b161fd8668854b19cc4d683f5059909d65ef8c4f0206290c5e484150ba109a60a9827305410476520811d0092074a123c8630ec5074652085cd022e01545ce41c59bc2378c342889d006506c61e38b168233100425340319ace091a007c00f08fa11cc33989c5120626b2007c00f00620dc433988a6806329341a0800f06e20e2c1b981b3023220fc4ad400f84ea003c0188a410b0e0844172814882ff282c3a686a8829323bc257400f8062290452187250c0a2f0400789d3068e2e34477876104d221044278345143e06c449484ae801f290c526834102fe05245268a43149205fc08c8341058e110c176827d074a003c42e4149836620fc1ce83e281bb23bc3fe40318062037433988a681bb0dc4524814901ba00e405481d101e611845ce82e310da239413a87f4829300c41348a430c0a1c945e08a9f12d205220b7c8e5094100c652480a9149a0d0415282e5006200e41cd81b30ce627144818119107e26b45508a3111e21dbc0e28778806319cc52680a9075a290c4b486050e4a0a941728a4d068202a452482cf058e0cdc09180b10ede1ff43fa82c5100a25d41e58383070a17045d58a530faa010c0b7861f0c8600c4244878f139a25241c343cb949a0b1c5218605068227141f4897f07390eb60d98af10f350e6e01c8341059e0b1c2e08337024602c43fa80f2854b066c15243938ffa1adc3ff42a58ed2293415282cb03650a965268341148605fc15241c5838a097a091c7950669037606e8122871f23943ca8b988713014c05242c59012277c3fe41d183a20b121c3c9dd0d5d0e0623e84730dd50dee000876e86df30442ee859486c72fc450f436183f2178a1abc3ef08060fa20a0c2a70282052c19c434b88f622aa19cc9c70e2229b414d43278d3e35ba192c3f3088e0d2c242431985020f2c1d8430b88e63a4c734851e861318bc4f34249849223ea172c00103610526328830b02910ac600586c5193a0d92152c39d002509666b38d7b061a2d2a123cd6f15a5085602a849882df281c0b741a387ea004a044c65f18da068c33282e50111084e33b831e841b297c33282038b0a07e410641ff88e62a020cfc86914f2067a03bca3f0aae03e403b401f8e8e1c5c3be401d803e007400c8a3f015218720fccbf50bca2fca0fac66305dd07ce6648ccb036a1b8c2e541a59af62d540d240d788ee035a0f3cd711b06258a0dcc93f0e0d001600285ee829f19cc0a741b5999614e4664400594f200120d8c1b91486048c0da8a3f036220940bf883f149a0d041ce861912b506e651f8123036a2bf40dc819b0dd62a0402a8753104a20f441f84d109a62b2427982a7149a0d045da83f70f0e0a64518807905e607141cd80090ec6152c29184b4838b0e4c1c78b82837328fc09181b5104a29341a0883f0362290419a41b5824606ce4818bd2836319cc57841a5861a2d220cdc40906da1de2091c3710246066c26884d3034a293451f88f514860d0416383e302fe0e720d2c1cf0292290c47a414993a61c943028a1103b605220d1cb7b07f5067e53481be833728fc52081190152048c5288a4d13a6073c47a8a430e4a1814508896903b62f044ef81488303359c51483670ef905be4638652827b06c41f14123824604f41b883f707c5048e091826902de0dc41fb83e282df290c392860517822a7c5088a430c0a1c945e08a9f12d2274c3b387610efd05263b0864a827b131c5214123824604f40a48a3f149a0b1c08c834102de048c09e8a3f149213442698a4d06820b1c058873b12ee27a453a867300e6240c2a6894313d61d6c27989a10a4607c43a4882f0e961ca4322416f94820cd20a4ca430e4a25a430289df12ee27a453a86050e4a2714339899d027504f609e8a3f06e2290c5268341058e05fc1ce83e6827b292402a861f036e06cc51f8753149a0b1c1f08383070a17043c384231261048e091813d0292290c39289690c0a277c4128af31206192a0a4c37d08121de209ec37d149211543a0412386fa102451f8a4d058e0d043bc8a4302fe0e744e1410b8a16209c34a4101863e1c1a072ca43189e21a44a740dd800210241be83e081af0dbc10a400181ae15742b0800101ba19cc23580e193d22a0a06ec07301af2924049872701a2035c33980010e22015441289e917162a0c4878a27148209745908a4111a6144c3cc8ba90152048c0e940d78ce60dc406e800101ae2b2446985131752169422940dd94860fdc1f140d78ce600040498a4101ae02a43938513148209744698055104a27a40e980e102460c645d48b210d51035e1b8879914860fdc1f140d18ce608b2038c14902dd0176273893280032934049872700aa000423e80710ce627a437583af045a042c2b985570aba276434e846b02e2062441f883b09e6290c4bb8b2b09ae0a9c49e837314920fdc520847108da293430f825d036e06cc02e874312a20a045e8817305ea2eac184819e80e311cc000c00100e2035c5248001020214d45204071800215742838671054a039452687271c7204f47498a7113d214d441e8a8114822f7c2828d7b03e6359c0c08071176a0fdc068825f0072151c3a885a281a30fdc1f1407180aa373400082a50ce2141c71c813d1d260394068855d0a6a29045ef883d0a0a024c5268a811af6) (ReplayFast.packedGroup 6 0xb4165831308ca04744218ad5011a17b44bb840905760af40e88e490002046c08f8bc9082a067c16283110d961b442c88c9d0a92313c08186b5058a0c445888e3902aa262412c83ad069a1ba41cd83f1070e12dc7308abd140620b46f0872305b20b5c17f830302a2228c0d7806f011e0e9a016c085148229340668a49015239a400788131152038c23e86730e4a20ec41e87670d4e17246dc8d7b061a359c5ef8549189e040c35a839d19be1454368859108da23c46e68a4104ba37dc71c8c9d0dbe2c6412c802d1af60c346b38bdf0a92040c35a839d19be14543688591121e11ac5ba8105082a12bc4978923013500b64d6802d07f20f6405c8797026e319424b8363169a0cdc02a8d6f095e2b4c0fe40b98e4a20ec41e8767041e095c4788a41030e02e44ba8b9d00aa091a016cdb91af60c346b38bdf0a92313c08186b5073a14543688591193a1b7c58c8259194e20ec41e87670e4a29343398a411bee0c2c3cb81370bf2125c65a8c65073e32f45a684951ade2b4c0fe8b9d005a04fc15b430b8ce626b464e883b107a1d9c6bd830d1ace2f7c2a48c4f02061ad41ce85150da21644520835106b223c43928dcd1bee31945a6830b1c72001c12b8615073e11640a58bfd1c910c2e0c380b912ea2e740828763047213ca071ca41149a0334478853d011a19cc4f480a9102611f44d58db91af60c340428d6717be152462781030d6a0e744548cdf0a2a1b442c8846d06a20d646e68a4904ba39a46fb800f1c72327436f8b1904b231945a680e306ee11f42368e6912ee24bc49183e71c92396c1f7845c81c72e740e88055023e126430a80e285c7293c197833316da337c23e82cb14ca2c1408e89c113762c441698c9d1af60c346b38bdf0a92313c08186b5073a1454368859108fa11b42388a4104ba39a471c86df194e2c6412c83ad069a0b8c47688df13ee116402e8e491ade004c56983ef1b8237541d28a0307ca0c2c73083cb1c7a27ec0de88fa85c735ec1868d6717be152408186b5073a1454368859108ca02340878055095e31944978b4d01c50b4e5ef8c651699083e1cf86030bf2130427941fd926e24a4724818b9cb6275205cc9c1137619cc27687fd005a041405c86a30a3a15f20c3c8f1107a1c943398a4101d607f44dd89c113d225d44b984ed0a2e1ff443d81050316061c0ce41fd973a00b4169419d8bc213ca071ce4908b1026e7248e5b08b102163928a4d068227a43398a4914820974054800f07ea0a0c399808514821ccc1fa8725149a033433988f103fa2d7c454847d05aa083c41e883b0ece1a9c04d8797026e1eb43d5846b03de125a04dc1a307ce25dc3b7837b02a60b4a042c34316da0ecc4f8847108da11f41ba811d0eaa0f9c1d880850752100c1e8829f0296067404e809b079e2de417582b90aea01fc0718207840e1aca169c105056f02e42bf835e841f003c5268a410e6607f447880cd13d219cc524825d0152047456a8a4d05060fd45af847d0eaa0b544d383b1010a05920fec313059205be12f875e82ab35ec1868d670a9202ac1ce8c4f02061b7c36586d10b22329c39280ef0bfe2c1c63286d5169a0d344c48259105a280c1f2839b07e20e1c25b8e61157a0f2c7248e3d01be23ec4fd86551baa265c6e08bc9064e2b4a0a0ce3d07d60f2c43f839b0825042612c86e9105a0e6c5018abd0831036e55e8444819b29040548a4906e211cc55482d114861c94014807314a20f8c52683f9019a23c40b7832b0cfe036c21b81410f2e01ea066ca41015211cc5288a4d138e20941b883e307e60fbc4f4867314920b44521825d146a2b54046888f019a10a421b84250d4204240fe80f30bda05440aa893903a2102c22b8461133e255c1cb82a30e3625b2066ca41015211cc5288a4d065a23541718359066227a451a808d104a2b544e3837107c60fcc55483f907de01cc3398a4905a2290c392807b0f2e03cc0e8811f12ae0f4421d844d0c0e083c471884d05b501ee5268825138e14443398a430e4a0adc03d85ff0fb62c3419c407b949a290c392862f019a01ec2cf42d188e623d206dc2d105a6290405484611756013c06d8112891f2904521803907ee02a41d98375028a2a240ca84e108060f440ce42d586ee0dd412f89ad00f20b52227cdc108a50b8634285f1105a113a16ec2e105ba0f6a243c4b3090b1bc41f285211c9112064fd84b71c7a21fa237cd7b061a1b4222fc94102061ad436f445d875a114c1a68dc10dd22b4c1858d6f1cc20bbc55e8c770036280c0de882c88b711cc3b441bd9bc2378c407830305f606f222ccd670dbe329c58c8259075a114c1a68dc10dd22b4c1cd8d6f076e01741c3801b181e12dc4078a2488a70eb46ea834d074a113e3748a0307362af4223c3b7088b3984207443f905a109e1a68a030dd22af4211c39b08333984209c3f1081f12dc1c3440790f621e444c82cb05e501ee5218b8f158e01ea200cdeb080d0fae20c86ec87d3106472943e593b61bb21e5c9db1ca50f1e6ed8df0875b376436c43a59bb237c21cec66b0d89002e00586c487373a4c333438b9d261aea1c3ce93087d059e0b38a3e870b0f7415d852e86730ce452340e981d2291a0b8c70102e10e0e4bb86b0808b2b14022417f82fe292a10dc1030435042e0858a4c866f117c523432586e21162184c9451495))) (q (q (ReplayFast.packedGroup 6 0x26aa004c02d00de290c0048377121a243c108814909a6010a004c02d149a01bc52188ef13d219cc00483f705922e8423e83e30bda097c15e875280133734007802d00de293452182e9061a066c7248c5112820fdc4778d7b13d219cc1a08db91cd237dc71c88a919be026c41e883b011e13cc153800906e20dcc4ad878708fa0de44d685d30da2164400c8db91af6003c526806f14860c34454802d07ee0d041b9895b08fa174c3688591137627041b88cdf0836066c724886718a215344778e691bee21cc03d8753007201545ee8c9d029213544b985d5050e2f2413385d91c7236e4632858307f6250435a86690622198c05d81a51d2624fc6b883c91b82373445d40199bc621ec36a8523069a223458c801914860fdc526834106e6256c23e8371083619cc141804105aa0ae442c8061008e245200cc259105a280c55e86f107360edc1c384b71cc2297400c80f48013003c016806f149a290c1748c65061a106c0cd8e4907ee219c6288d7b13d219cc6dc8e691bee38e410883e3001205244a1893908fa11cc1bc872309a200045398b2b179219d411985690cc61b540cc8b1905de0d3415481a505c1026e016806f149a290c1fb88ef13d20d0430d88790136290c151879704d601ec108409b810a0dc41b9814d08fa256a047c54d11de19cc2b684d30f2e09ac06e829107061dc4402847d135a1d2413340858a52066c4f48211001205244a184d104c101ee526834104be01e41798a4307ee01ec17f8305071a302a03dca4307ee29341a0825f00f22e0c179832907220c14605406f805a01bc486890f07be010a037c02d11de29344f4867300de0b2c2328ba10a5211f42f683df12ee10240c88149168e250a037c725005a23bc52689e90ce60d04454806f107a20ec484876708fa263440980af01662e6c12f83e307be03a41fc83f709e601fc2fc84970c120bcc0af8be703b604ec233854b080e16dc06e81490f4a1ab2037c02d00de1c94526854d11de27a43398341029a230c30d8879108611f42948813015e02cc12f83e307be0fe41fb807b0f2613ec07982ed0ec620a403f85ff091501ee3928a4d0682010c3b382a70bf2125c3048b9702be152c13e89a680df1c9452686730682294c22182c7005201cc03283df00860a9c2fc802510ba263c13e897f05d9010e47788650a5900b60168b8d005a2924520835500a609745268aab0152294c33989e90a5e11f453283770e420d041a9811308da10341f383ef07f21a1c0468465059621f43aa811f0fbe1fa4037804301a607743e7406f87122e4c225402d97be15245248a4104ba02a47348df7001e38e46bd80cd0ce627a401683bf15062dc418b8825138e0ddc487847d141628146b3811d07c62cd418683f91486313c39281030d6a0e740428db708be1b2c3688591011e19fc5b68b111b9a1b541a6809b04b22c6466f870d0e1e01bc03d810b11d1026e1df8dcd105a280c1f2839b07e20e1c25b8e61157a392420485ec811f02146db8d7b019a00b418b830d1ace2f7c2a4867313d22a0c5b8847d166a313c08186b5073a003c1bb8a4107c60fe4521882508be1b2c36885910e4a292412e80a9023a281450583bf1cd237dc71c88f11b9a2b5436a806f069a0f843868409057a337c724811b16322c440844085819a19cc4f4802d15062dc423e8b3514861c941bb83e3062e0fe45028a0b104a290405486c115aa216c428885700de146431b8bd480e31bc4211406f9486221c2ff8253073d00b6520800f149a00b452183f7007208f403782c904be0ffc1f18313091d01be5ef8549005a314408186b5001e2934521830d0336392452088671b9a0d046dc80cd1af6292412e88dd015239a46fb8e39102602c4454806f08fa337c64e883d0dbe329c2bc8b190da216440388377121e08443bc82d311d20af402e87ff06f631940d2880b179200fc49f827b1ae20f2422740719b7235ec0078a4d005a290c1868bdf18a2040c2a486b51152337c52080390682292464e85790da21644054833306a2204c23e8471033639246e680cd13d209747348df71c7201c433989ad001e290c11e83f70506010416a8859054a07b40c980b7013d01c6038854902061ad46dc89770422319432380f5169a1162038cb9d1272015400081f7023610540db8b1108b100b65268341019a27a43398a410152003c01683f7007208f403882cb0592112c12f83ff054e051416e83e306961de4270847d0626100c1e88a65022e03c4486808d0f061f0c3114071949a00b439283410ce629040548813066622a423e806f107a20ec3b386a700e20ddc2358211020a2e72038ca4101522934409847d0ce622a4016806f107611c41a08333001e0fdc0cd89e9149209741bc8071149a08f401c83410ce6292412e80a912ee08443238b6f06e6097c03c8b8312620bcc1408633053e25f418082f1035501c65ce841d127201540fb811b0cf605dc0b0406f948202a4409847d08e20d040588333001e08f41fb819b019a27a43398a490a7a1d544d5808d06ee08443bc8b9d03a2100c000831908ae08241e88bc302a201c2016cc4f148229346e683411b7203344f48673149209740548df7001e021417180851ace0c345ef8549189e040c35a839d148229346e68db9019a27a46bd8a4904ba23740548e691bee003c478835906a2) (ReplayFast.packedGroup 6 0x144c4698825056a08fc02284ea84a728fc40184670bee127a124c829086505ee16380c9018e1704522824f08ee102447d8a61004e2294048805708820164121824102f60fb2123ca4b049e28fc526851311a620944e384510bee12a415a41ed948a097402981ec848b156c2ab88a0847b11cc5408a44846728fc28384f881fb1c5407e4217966e0f1a107cdcd075908260da81a883bb12ec30d419f9baa0f1c5a981dc800f18540038912826704cc0cf41ff8d1220f44d5416b867a112c19940039bc2378c3c4800306060922090c5590b8d03966278bc7147e039409040b79c7237341d6834d1ace35bc724847d03a200c46e0816b0326375472c8e5b13ea0f1c5ab895f016d07f64bb84ae80c71034031837315110086520825d081a2ffc0768021050225441d481ed877a0b9a0afc47d07c62a9c3364137858604da037ce39075a0d34724815f1b8220b46ea806e83cf11f454041dd957a39845e7885e832737347248dd5078e064a095c40d0bd904a672c8e5b079a2c441e981290255076e3d48596812f025c52641d188fa2a0204bc09705020bd20e3c47d141e0d5429741c3904a28620dec0ab073903c65fa8bf30352179c07841b19b7238e404d8e5b12be0f5c39186d7069a066671c8b410e2a01be50189fb157a38f4378887f00dd04de6b7882d1b06280c58a82bf026d065609f882c82bf392471c8de11bc627d41df889f14ba36e422741419c7237341d6834d1b8637540a083c71b72280c389815e8217064c4fa810a832738e45018abd069a109c00c80f914b905ae00f816a830f0d54340852e82d70eb421380e3108e20b2095c12b14ad04de36b89fb069a04da0b1cbc711f228fa0b0c1e71b8104de71e81368217280c71c86d713f61014085415f979e042a0a0ce391b9a0efc36a882d1baa0d3450189fb028105562c2893e829f1e044b48b84828b09640188dc101c504fe2c281f9160d04de1f4808f87d6023a090c1a90cdd047e2e786e0823b0d442f5411b947e244c1b788cf0d55042e71c8e3d07d221fc25b8387090e2dca084cdb901c637041868b1481eb27a41bb80c5083a1b0428d40f18bd2153a074cdb90109038e6e683ad1baa0f1c21340db8da61b7a069cdc105de00c2066c8ef102902e61ed844a816f2af400c40b3870e2dca03dc6d7162a0d343748dc107362d0403d40859af6373404240b1905a006c607880e80331bc4038839b1cb2396c1f883d700320e1a054c2310489027e52581c9152902166b781a51b06114c03ecdc1061a2c5203dc3b71406036a037c39b0109007663b8c79038e06fc0e1801c808f01ec1fd40418012292c52481cd151d00fe65a888d0be62b5a01cc30d0e8d00b614e801d85ee0bf452b400f9bc2378c17d83030be90026004800f10420074004800f005a283c004402d80e62d6200eca0f1715003e004800f0ce60c9200cc7230901003e00c8009001e283c41b89e90056007452183f708e60f8a00ec62b0d39003e0078009149a0064521879508360fdc4728a41141e20dc3398755068202a41f3819b00720dec1b5801d1016180401f844b177e00b456a401980de01043398009141e27a441b8047003101be00480410ce600ac03e814f0c5a01bc0238ba680fb00240208571106e283c32488c105661e54473854d0ce605ac14b8047136d01be01480428083010452486730012283c39289711482014c41b83551532272a020c0090ce60c945208837141e1c9452688e50f2a0d040548a4912e201bc4f48755153211ec020831500f9010652682e50f2a290456a80410242047c1f089770aea240418182ab087901be52480090f2a23943398325106e01bc54c8315064601f607983aa80df00243398a0f13721c9452489710f2a239419282b3106e027c34e8a99160a15dc4dd86490eda2304037831b0756272c4bb8975042201545bf816b0ffa095c3db84dd0bfe1a5c281838e80df00244728a490ce6283c3928971013e2e9c41b80af1c92337c5ef8549148223745388bc900f21ad4632896110460c4458c8795015227a408e807d1cd236e46bd830d09ca1b442c88a4d0682003c1928e390ebe37345f28ad51ace096436a8cb500de20b40448a5d080a35bc0388ad315f102be4978b6b0931027e6dc8d7b061a00245388bc9141e1394368859119be19cc3928a4912e2290446e8bdf00f2239441b8795015229341a0800f1c7237344f48be515aa04746328e6915520b440378b1100fa25846278cb50516116c0cf86d5063e09d412c8e491ae20f24383882d1b821c54389840516ae10043748a6a81373734229408f8736111a042c40f076d01f64078b0702a220241c9407b908a2bea001c217000606f203cc103108a06c2020ca4d1106210c0e9811d008201be526807d060a0bca020c0550ffa119c155829f005b0bfc4e84009801200b452183f70ce627a441289c7010e2ec41f1402d80122e34392802d068e19cc4f48825138e15345d883df08d61c44345872b0ece17e411c89e9104a23bc249861b0f8a222c0428163073d002652683410ce627a4004806f005a011c020406f948624d441883f71502205c4b7823d08e211f41ba837304be29940a389bf00f22e0c1a782f305020e440ca8c030e85011e487890d07be010a020c009005a19cc540869b13d211f4239849d003220f4484401983fe)) (q (ReplayFast.packedGroup 6 0x17bc0188039061a0e7436586d116c623bc6e68df7004e01140338a450066066c52140679c92240c4f4854d1cd2291c339800101c21bac0338db900e228146e08dd513f605244b985a881232914540408f94261f8a019c027008a28fc07d8091011e29144f4890312d21cb4524825d091a291c33989c50c0a0a1400083990366282c41e8767176606ec12b850902b606ac0d78977057a107446f89490b0200cc13189f8811f2f1c32f8a4518ca011c35a839d1ace023c66f8515147e2904495816317ba208c1888b190d9a009c2ab809110ce011407d89031c9237343968df705de35bc39f82f901fa024451f8a411492009c522872d091a0f7c28080430a1218b42fd815b0d9227945d940fd8062053c24683df0a9a00e46dc8e690a02010c6e08071004a18b42fd82391baa27ec5028bb31bc2378c44a81c4812328fc048802681f703ec07e8a3f004e053c5268a49148a102412e88bf11f6060c0bb815708960f9c1bf8a130d02245c03f8bbc81fb28fc048802680e336e40188dc1042e083c501842b00e103de6dc8bc7147e27ec07e8de11bc627d409f870701ee06fc49f40fb947e2904013848d07be047c5248a4701f616ca08fca3f0122009a07dca450e5a18b42fd86c9176606ec47d408f947e009c522808f029e29340618255145a11ec022848d01f6240c08f84210d1a063c0be8a47177a27140008507060e09ac2fe815b03560e141f1411f804e024451f40fb804e2914047848d018609545168a3f081203ec210817d148e2ef430781ad0a0e01540ad860d04d503ee51f80270123291c5de8507048d023e047847b1492009c52083df091a14044778a4512d228fc39684c9049e04bc021850902b607bc0be81f703fa06b2047ca4508f610342f64027804e291a038c417163a01c423e808e804f28fc01388c90122290c2648739008a20dc52489e9005608cc34e847d023e165c3ca846b1496291407d8a771142290406480c71702097c5ec80f30b12077208fca3f0ab6228452240fb947e290c39c8a45049e03ea048ca49149611ec04840fb947e290c2648a4511f6037c13685ff0f1e190a065cbdf1482006c0aa4091949622ac1ba83730e7a2a54522407d978e28fc106805c80b336e46b788fd1b0601f404d40579b7235bc47e80ca804f292c23d8ce11ace2f1c32f8a4518ca011c35a839d0a2a047c71c8df71496011451f8e690d362bb46bd8a4117ba058c18686d1125614d4477882306222c645518b63032e290c6278739099220646dc82591492228448f82450192031c07d825f004e392413d856f049217c440180e3172a37042c18030804f2914127869b0026298420488fb004e0fcc02b809100b2090c12041979496291452488a10192031c12f88aa827737dc107834d042e038c5018e591cb62af44af80191b9a375208fca4b147e2914524824f045608fc34d847b15da2a54520855b0192031c29a80fb04be22ac52184c912d2047c4f4826108ce09243cb827511d1047e23d87e280f72d2403d410990ce290a07dc11f147d032e6c18108808b04ec51f8a4701961c9c0228479148a0dc40cb899f13322bac11a83f7042203ea11aca43099217fc3218bd883431e645904197948e011423c80cb0336290c52484550e822934039879882f71f2c0d0413b948a04ec5238045019611e41b88a3f0e4e05ec0ae8741149211541638029141e00040cb88d9046a0dc423c83f707c508d60cf8a410669065e51f8a47008a11e41b880cb0e4e05ec0ae874114921154000813b0052267c0cb837108f20fdc1f14197948613242cb850704d6287c0cb419f948628fc393853504a6037413587a70e6905ee03980ca8277011409d8a4482bb28fc526817b0a26234c0ae413b88f22a0207fc0770f81035e2318a3e819701145238a49046a26644cf89a3131e11e451f80cb133e0dc452580ff01ae084411e40ff88f22acc520819e8197290c39c84c901fe290c5258819019613d452040ff9496293406b8a430bfe29141b880ff01de2bac321813b07f212e211ec42d083908d611e8a47149201144cc89a108f20a04524804508f208d4522428186e228fc52184c90e72292c5678a410a6a20644778a4d01ae291442188a108ce092413dc79711d22f6413ac0f303de12aa11ec04506e211e43de4235949608d445041a183421e2c150411f8a1a047a11ac0c9018e2b0a0f8c33f046a0c72022ca3f047a01145238a4514e207c452184c90e4e09d4522847306fa1f8a13ac00100e600a42398799149a0b1c1b88bd90e6a09ac28385350b2e290446c833484d71d9c3b5829a84af1d9c14d88e914a9091e246834483e311cc47a419f949a20645ad417b949a234c4c34045949611dc670823d061a35ec5238d67178e197c51f8a4518ca011c35a839d0a2a1b44524817b01de03e4576891f114229045ee8163047e156c495882306222c645518b630be2095c7248045058e14ac4f98dcd024237dc73488f51486313c264881910d236e4309893304b200c41078dc1042e280c21586e904c238e40cf8713115e1c1a0bdca49148a292c23b823d148e28fc576891f1142290411f855b0192031c12385c102f6094c29a82490f2e23a45ec88f501e612ac0f88c0084c3290c07c80ef124e25a42874045947e293428988d3104a01142cb4257949611dc51f80d7149a) (ReplayFast.packedGroup 6 0x319402386b5073a036c36586d10b22293451f80011c92000c43381131c72007c6288663017609640458045004e291c5228019147e000400189e90072293408980c300ce0e142f6408b887200c46e08e690275019e1fb83e2803f0fdc3398067148a2ed4524825d13d2030c1178a2d03e205f40c6801f0116243c486826a81172914524825d13d219cc24e8a6504ae11d41538a1f1756056c04581ab08620814050857480cf18cc34188b704dd007e0ff837711550066522819b0005004e12980dc800731945e38c4f0cc6290c32f8a45008e1ad41ce8033148e009c010830d1af637dc0228d67147e292465a80db0d961b4406f8bdf0436262465e8aa316c6006423e847b19be12546b78031003e019c5218033148e32d46328bc7189e198c51f80df17be086c65e8a49003211ec66f8495004e11f402286730c6611b42388021061a35ec6b3865f148a011c35a839d01b61b2c368898915462d8c71c8df70a423734001855d1cd22b6c235869d1b7205c445b8137075e287c6f18093126e21bc2574003806614845238a4500420c346bd80451c7237dc6b38799149a36e40098e6907de000c09b406793d239a45b88db91b9a01ba00cc021061a35ec6b38bc70cbe291463280470d6a0e7406d86cb0da2313c3318033148e290c51f80df17be086c4c48aa316c632d465e8a49004e044c02286731c7237dc0338e491cd204cc2ae856108d603846dc8259041e0d340aa8a0b140a1c3c66f84950062370410b80e31406396472d836f157a0f544af895d17ea006433b81010e290556523846b01c22f7c0584133808a009c0108a4300ce39a451f8a450066291c0008e49061a35ec6b38bc70cbe319402386b5073a036c36586d1189e198c06f8bdf043626245518b63022638e46fb87991b7209640998a0b140a046c02b413398ca2f1c6278663148a197c02380db0066291c5218a3f01be2f7c10d898900421e6402280671cd20c346bd8d670d6a0e7436586d115462d8c0898df70161015e10784271b9a015a08dca3f09921c9c72c8e5b06de046c4af895d0cb6119c0eb82a0816336e412c820f1c92313c6bd8e391ace373403780310266109c02bc0b100ad04ce6278a43178e28fc72c8e5b07aa257c4ae81a90cee17ba033ca4508120db41f0400580ce04cc00240df9486291c0138113004219cc51f87270aae14d447783df01be11f423d822d0e9223842df85af0b7620ec3c985530522235c46784e310f1037e0138021148e291451f81550042291c0138a4511de28fc29a80770226292412e8a430992056420481ab01be085439a88e9093617fc44d4155800205244bb85ec8227291c0138a41147e0084522811302aa11f40974155822600841868d7b1ace31941588bdd178e28fc520892b148a01e406d86cb0da2291c0b1828b15462d8c65a8823197a05465228867008a00cc5238a3f004e01dc2ab80210ce61c9c71c8df71ace04bc23d8cdf02fe1d244998d6f0062007c0cd8e4913d2059c01c8e691b72370404d412f87ee189400087710291044e51f8a41148a291c013804514862064526811308fa29045238a3f0042009c0978001029225dc2f6412f881217b2093c62d0bda23a420480010edd044e3398727148a290c1ef8535022618b4279869c822722446068a2108f6024c29780fd857617b2010c0270042033e5c68a4480c718cc18489ce804303f41aa8a4d01f6292402280270066291c3398a3f148a2e4c206825d00a6044c1fb841100960744173896f0d1e27a40ad837706e607b449c89ad028e2e8434083a3051227044dd88d900421a043398a3f0e4e155c0bf86790baa01fc2ce8917019d0086031802102e62802089ca3f008a009c0198a47149203f4526835501f639a46dc8bc70cbe337c5228c65008e162c6b380db16321b342c8805304ba103465a86730e4e38e46fb8a43189e132433184111c92044c1aa80fb0ce628fc2ab811f08fa2a02089cbdf043632f424a88fd041e0d34540847d0c6603442ad855d02261a742358dcd107e13cc0b88bf70bf2287c11c88d90c9a056c07381a70cba0b82068ca3f0ce611f43198a4500a609742068b9306aa1c9c0688bb70d06054445b84f306ee11ac28387c30dc2023459d812704ca0c8413c40fd804e03f45c68a4481fb36e40198a47004e290403b8a3f0aae24ac5ee8cb51492011433987271c7237dc6b38bc7148a319403c82b10cca036c411828b0d9632f4366859101fa39240aa81d10096219c49a8bcd135a1f444e089bb1cd2203c34d8cdf02fe047c3a4893318a2059c2c6812e82ab28fc5208a45148e009c2ab80450ce6290c34d811f08fa2a02097cd6f063e1cfc03dc36700f5047e29a86831212266c48688b681fb29140cd8a43008a291c51f8a41004e291429a86730d3603f423e8909121a127207eca81148903ee23d80c30a5d02464de89670e6101c65e383fb194e32f451f81310dde080c33740338066009c4f48381148d00e641281a1142900ce01c8033148629140228027147e01c40198a4303362912038c9e9148e00040d986eb107e2ed41fb85ed0576057a02bcdcd075a2f1c51f8057084e06542f7406797be32d45e38663193a206c5248a3f06c21a7a01ccd67012235ec5e3803318a20fec32f86b5148629144338c650cc62c3c18880bb154628fc520892b17ba)))) (q (q (ReplayFast.packedGroup 6 0x206452087990ab6291400f8825173e0b6c0f287d7193a39a41868d7b19c2359c5e3865f18ca011c35a839d0a2a1b445ef8c4f0cc6086c1888b1915462d8c12a814f160a17b445e89771bee038413786990ef613bc0d487f9172a17942c1893f173a28746b780310e0e060452e8140804f006c5238003039e2cd4070401b811627a45238a3f00f6290c39c801b0bfe17b44bb810d018a2f644cb401b949600bc0618a4d003e000c3608e69148a36e46708bc70cbe01ec62783fb0d6a022c5218c9d0dbe2c6412c8ca718ca198c12a89e91c920c346bd8d67073a14543688591148e28fc39c84c9039e024c2f68977057a12bc0138e39041e36e46708a4b0f2a023c6fb8dc10062373402e801b14f218fc583843e804f1ffc01384670f6a1eec28684eb01ce0794082819d03a5009e0018a4b147e073c523801f1af62934017807b1b720c346708d67178e197c62783fb0d6a0e7428a86d10b22022c5218c650cc6327465386df1632096473480930bda25dc71c80c30d82083c724873909921ffc0a984670d0a0aa40518a47147e2324119802702f5028e6fb8dcd032620b46e08427006218fc00d805c814317e4279409393d2290c39c84c91496030c4e2890312d2181432c89af0dce20fc23385310f9208ec3cb816d03de246c49e408f842e083c3ca8df7166e042a045c02f1496000c5228a49039622fc047407b9496000c52481cb03922a6c01780c3149a291411186c107ee22ac5da85ed0ee2128c5d582bd02b605e40d74067948a06dc4c0402f948e28fc520853512562f746dc8ce11496007c1868d7b1ace2f1c32f8a49193a02ac0de85150da216440338a4b000629240e481cb1536290447783f70bda22ac30c890b12ee0ddc12f873d06ba08940ad82bd035e05e401740679486313c264873907f612c416281070dbe262424a82590062083c6e0821700ce007c5238a43147e290439c84c90a6a000c0e789c50cb225a452286290a1a15042f689770812033413d88e903de128a033ce391cd2019c1b687e31489019e72489e9148a31942f6897702921344269846b032210740fd80671bee042c07187150c7e1c1c00d893e80cf007c51f88c90f2a09cc2b3401f803e033c033847b1495019e0958a4480a7097451d8756803f007c2398a81148900864818a0c803f28fc52380671496000c0e78a45081a292400f8a43004211f403b8a4106aa014c12e80d10ab6043c0f482e680ef292c2ab811e80432a04522401f949229142068067004237dc00f8e391b72293400181cf00960744045847108da01dc0cd8a4480ef39244f4893517420de43bc806d06e601dc029825d03da0e8c30f8691147a07ac0f183d308d22f4418080ec80ef291c5228a4b03a2000c0e78935135a26ec4e089e91cd212740ff88670096337c6b38bc70cbe319402386b5073a14542068a3f0e4e29045ee81631256166c48480770aae1d24177828b16de31440bf8cb502ce16346b786cd101e0c7c39f82f900f5022e5228a8080cf1a6c522404594821854092824b02520452019ccbd00f9008651f8a710041009e41b8563117a1a72010ca4b0d36291200fca45148e271400181cf150211f448189ac80330ab407f4003947e009c5388021061a35ec5e3865f148a319402386b5073a359c00180270032108466f85150da200cc5238045147e15742b0801f033611ac33989e9150636e42c88e690aae2f7c43381131bee292465a80db16322a8c12c8c9d194e32f403e80b6803f00841868d7b178e197c5228c65008e1ad41ce8d670006009c00c842119be14543688a3f0ac215744338033148e01143398df701b62c645518b6315b636e47348259003e29140cd8002803f007c7248e39061a35ec5e3865f008e1ad41ce8d670a2a1b4406d8b1915462d8c5238027147e158402286730aba2b6c6dc8259041e0d34734846b116e12745248cb50aae2f7c3b3823900ce00c40448bf517e607e42ef8dcd05c1019e56d8e691b723734037401f98a2198c17780311b9a01ba00cc045004e00cc5238a45003227a401c8db91c92000c4338bc70cbe319402386b5073a044c010830d1af638e46fb8d67196a036c36586d10b22007c23e847b08e211b466f8b1915460964734808b147e01140138033148e19cc52280190002007c23e872708f61a9c7348bc70cbe319402380db19be2c6411689e9007236e4010830d1af6359c35a839d0d961b442c88cb5149239240018e391bee18cc341811f0c6a18f445b84f317be0a141bb846b160a084428389bb095e1b8447688df06de096c042826709da022403382ae811731443318b0f05de32f401881511b822f7c0748e59079a06c4096810080cf254c078401f808a009c0198a47148a00644f480391b7200841868d7b1ace2f1c32f8c65008e1ad41ce80db0d961b442c88cb51492293451f80011c92000c43381130e4e38e46fb801f14162814734808b008a009c5238a45003227a401c8113149a28fc00080030186019c455408b99be2c6412c808b017a0b2448b8c9d00fe329c3708cbd012628fc0138727008a132408d80e31b8200c42cb88d9119e028c52f812305221b6a049c36f18a2038c33180d281172ed404580c1097e1a02045c06707ee0f8a033c3850bd9007e02280270066291c522801913d200e46dc8021061a35ec6b38bc70cbe) (q (ReplayFast.packedGroup 6 0x2c3c18886cb0da2164400380f901de17c451f801b14e237dc5238a4117ba24ac14985ef0289001e51f8a4700361c9c4f48013147e007c00d8a45148e000c0038437085e10d40148015000e000c21788f4802b290c26483e307f2024c39a800104ae02dc050802f0121004e526815d05be1c442ae807308d62c8a003c9e9147e006c5238003039e015c10e847d08e211b41c08cdf0176007c1868d7b178e197c5228c65008e1ad41ce8d670036000c0e78057043a337c28a86d113d2291c23e8b711b7216441c08e39147e2924393805308da11c45388df710ce016c724800100261e5c734801506ee01b41ee8373135a2e840ff8b6f1382001c52389bb003611f4001821d003e073c51f85570a9a05243a489730d7a0064133400794822f7c34083690cca208c23a8311163209640038033116e023c50f403398a2160c0188dcd00dd001e25788ed11be001c1778084802b007c7348a3f0036291c52280011c9227a4001838107ee219c1868d7b178e197c63280470d6a0e746b3821d19be1454368847d16e236e42c88e39149211b42388a711bee08441f38149080629045ef8c9d194e1b7c58c825900c6000c5238a49147e007c00d81cf13d20e043938a4508fa014c000821102920fdc1f382bb193a2f7c5208403095e39a43cb8e4916e2087466f846d08e229c426480a3002a007c4768e690f2e1e4c1868d7b178e197c5228c65008e1ad41ce8d670a2a1b444f48a4700362dc46dc85911c7228fc5388df70006073c153806909e61e0c27089b1025a2704332811b1b9a116200ac44b006600543a7827d03b2077c0f0828f0106011400d847d147e291c3938003039e0c3c37289d90101011619988d9012211ac0a3894314e60a32019c003149228fc00f801b039e291c3938a4508fa014c051821d19be2f1c32f8c65008e1ad436f8b19194e2904433830d1af60e746b385150da227a45b88db90b220e0471c846d08e200cc00f88ed148e27a400181cf00360e041fb830d1af62f1c32f8a4518ca011c35a839d1ace087466f85150da211f45b88db90b2238e451f8a490e4e014c5388df70ab60c8418786e50d0218f44ec806900d632d4142809700ce32f408d820b14be0162019cbdf148227a4523801b16e236e4001801f147e29c46fb8a491ace112c14c8475009a011465a80330109018e4968c5100fa00c46e0809b1cb204b40dc81b0802728fc00d8a47148a000c0e7801f0e4e29244f48057070211f4029805b00023924433830d1af62f1c32f8c65008e1ad41ce8d67043a337c28a86d116e236e42c88a711bee004c5208bdf1cd2018c1bb83dd00ea26b45b789c106d2199441183111632096404580bf13d207fc24e8b7114e237dc16782570ece023c24b40bf98a2160c0188dcd00dd018e00181cf003e006c02b847d148e27a41c08a3f0e4e291402d80011cd2004c5ef8e4910ce0c346bd8bc70cbe319402386b5073a359c10e8cdf0a2a1b445b88db90b2238e45388df7042212bc3fd88ed1012200c233868503521434332882306222c6412c820f069a3274245805d006202fc2fc863b00c502fe6e08c510372066205dca43189e01dc734801f13d2291c00d8b711b722f1c32f8a4518ca011c35a8bdf147e198c10d831116320964520830d1af60e746b385150da2164471c8a711bee292465a8cbd092a00c46e080b11c92026c72c8e5b079a04b40d883d512ba084c38340b19c7227a4523801b16e228fc5388df70a42007c1868d7b178e197c5228c65008e1ad41ce8d670a2a1b446dc859117be28fc331821b06222c6412c820f069a290464e83370062370410b8a0307ca0e6c1db8387096e39841e58e3d01ee37346ea40a394822914060804f152619040f48880811f0bbc49480310315022e25787fb11da237c43b886f100e119c2aa84890a1a176c2a8405b8336291202bca3f0036291c52280a30002023c538800300b602dc5208bdf0142015c03683730d020e142f64057803e0c346bd8d67178e197c5228c65008e1ad41ce8a43189e198c51f821b06221b2c368801b1cd2132452380011c9238e45388df70e4e0f8c04583f90aba00d41428db91312164412c80b100ae282c08d40a1816e290400d801f148627a451f8a470e4e000c0e782cf017601b41b986810d821ff4257846712ea143442180a1091502ee00d8a43147e291c1f183f90e6a28fc00d82cf09e6007c1f183f9099227a45388a470e4e000c0e785ed01e60aec3fd83a10a5e119c3d7855b0a0a02fc12b40b79486007c51f8a4700361c9c2ab88ef0a6a094c2a6814900260f7c09389730f2623a4235819f0e6a125c07f855312d61e8c494821f0ba9016e51f801f0036291c00183f7025e1dc452084af0d82016c060825f07c5028e5228093881217b2048ca3f148e006c39388b2811f28fc00d89e9148a291c0d986eb107e20f45058247011e28fc00f801b176a291c0008a71000602442f6812f00da2afc1c24013803e28fc523801b0e4e155c0094091947e006c048890313d229c452383e101e60aec4a18aa51772035a047ca45147e291c00d81b3107a066c123408b91d20f8c1fc873480f72f64079810d09b900be46c81231481006e0018a4b00360734524401b949611ec00d4027965a171a00dc0031496292451f801b11a6291c0138a430e7213240e789c70a26) (ReplayFast.packedGroup 6 0x2c6452f8aa310d605d40268015949200242f6840b016a088c201800f0812392418680171482010400a802b1c7200846dc8b09042e10146e68be51baa17c402a402193d22a0c2b5846a802f005c23d80090eee029c52482211026203452786c108ca013c052808d01b217342dc82bb0bd9005602089c5106e005453d8c06802f002442580091492005c23d873304aa08a40e5800c802f11ec6b38c650012292464e808119c214541b28a43189e250401f801716321b3434d830d1af62a8c02087a1121a00ac533801b1b722d24011890f004e2f24331833710d601644818e39196a1fc40418217080a20dc3aa825511ca02bc724834115320ddc4f482e5014e1ddc1ab82311b9a2f94021897b1baa00841ac8351001e185402acb5700cd00fe23f812b0f2a239441b89e9007e2ad409e87710032054c28d403f80820024524847f14f604ac01589e90f2a23943bb823f106e015423f803f025627a43ca8837131603cc11e890080ab26bc23589a902d2080413880f2807f0db43f1402380d60fec5ef8121179100864e5811700aa03541c783291369006e4158b88802b2714010400d84be2822002c47b000a1a6c522400780062822002c089000a20dc00183f513d2291c3b8873700321e8447288b904e1001652480b104a2001c7248cb50126000c14183f51af602244f480151b722f1c32f8c9d037a02ac5238a3f1bee024419e80c31c72003419a801b0d822aec23288831086028c0118a090bda00fc3b88019143602345218c4f077603d44d783fb04ee112436f84670fee015426885a7148a31945ef80050002039403881a516aa33840478031010a396452e83d702ca017c17540b19482024c00188ef07ea27a44bc8c09027a1dc400c83750e7a006c28d884309a2119c3fb40a3800600341fa8a7d153a18641ba825f0e7a0af445a4007800e2912042cd7b00e62c2c10b8059010902460448903148e27144f480930006030c00d8a1b135d022600183710ebd020e6bd849510d6024200ac47b0162022441080a3148e239451f8083148628ac00a80930166157c1ad885715a902ce51f8a470e72231428984c90b2d020e4e38082816302245238a41014602c440c8a428163290451f8535138e27a40018a7d153a244439b89770386120c05881e7148902c64f488e710421e7c062888504d1028e14a80028113024c523800301122d1406180a0811302245208819148d022652180a313d2291c00183fd007e292407081cf104a271c2c98093001a291445080c90111028e0018093169e0e52042c34d01090286001873714360382041c9e90d1a020a049ca47148a024c5268825138e27a4001847b0e6e03842c981cf1492228406480c7013705bc00140939552000a033cabd07ca019a042c6e9010901a65808068810b016c501808516e5005651f88c5002902461868b0880cf018c03380b2811f2f1c51f858f04121afa045ca03157a01a437889fb00b637541db8073070e032c49f8b6100c501a658e86f100b601a41db408380060ff4412803f135d01a61c3806300d2020c4304085810a0e1a044c00304be2822042cabd00c5020e20b8e38801701f4005408186ca002a03ec0470da501b64168217077e01b203dc0eb0b8500a6014800280f332740de4075996a290c6288867063d004e0098cb51492022408482ee802b158c00a406f9af62c2c03740739af60582037c30d02e901b66dc8b0880b3373402c40478cbe011c522406b948a15240a140699cc62dda033ce610715018e7308b7680bb35c439f405b9cd20e6a02cc6270759015e2c883ac809b2d8c36b4045961e0c4201fc37707c500e623e855703aa086201ac0130515005e01f8a488023004400b403388fa0de2016c01318ca1994411802d148900c61e1846e805f15e4237402d89ce211408340298f7e1ee42cb4015802a28fa002ccb517be2f1c002401f84fe00b2006c0c70019006e41f88371249005625e8790802701e4522400788120db41f04003802611cc00d801308fa291c4f48b711b72000c00f83811c7228fc5388df7000e03bc07c85f1043a337c1868d7b1ace2f1c32f8a4518ca011c73486b5073a14543688591002a392406d8b1904b2026c6e08031005228fc00d801f14e237dc52389e90026000c0e7847d070238e400a8e49000e03bc07c85f11cd22dc46dc830d1af6087466f8d67178e197c5228c65008e1ad41ce85150da2164406d8b1904b2083c1a686e907360edc1c384b71cc22af4501809b1b8200c4434807705de29045ef8665027e373441640299486314443381f4802b28fc00181cf148e006c7348a45002611f44f48381043a337c5468a43189e01dc0584013947e000c523801b000e004c4f48435002a0f8c1fb8a43099217fc03d4015886a291420483e0802727a400d8a470006073c51f802f147e006c5238a45002a0004724801f000e39a45e3865f18ca011c35a839d13d203bc07c85f114e237dc0da8727061a35ec6b380291486313c26488690cc609845878e3906221b2c3688013147e291c00d87270006073c16f80e1006a11aa009cdb90b22004c64e84e7026209640718dc10062017466f80fd01f500be52680e10e2200e448787828053001c1fb80198ee203141f14015948a0db420483e08027007c1868d7b1ace2f1c32f8a4518ca011c35a839d0cc6))) (q (q (ReplayFast.packedGroup 5 0x23bc51f8a450002005c3b8801e804b00345e3807d008e198c0228b19034a002c0188e49002237dc41e818902722e8c3fa8bdf10de37346f18057105a0d340454021801a08440018a4d067a006c33989e9147e1c9c4d8895900fe00a401087fb0f5a165a011c00300360fd4339847d147e1c9c23d800d0992266c01288b706ee11ac1f3850712ee165c010c00300521ea43fd401980060fd4008833d066a0b2416589e9001a28fc000809b01821dc400c86c10fee210c233401f8032119c3fb401b88e6000c5f54017948223bc00d4011800a292c5388a3e801b0034001847317d50036006800514950036006869b148900360068003067a28fc0088a410aae0a0c1fa86730e4e27a4522840d002e291423e8a80802f2dc43758a8100ee005c524847108da00e45218a6314ca012c5b782f500c20bb4160829f17a201fc08c8097013a025420f8833030a052c00f85d7040d006e51f80f900f50046006801100ca2b740e3814d002e2912008c67313d2004453f8017148900460068673147e27a4001833d06aa29142068011002e236c532849d03fe27c45fb8623017a0304521825f11fd005e00183770e410046001847d11a200441ba8186801b29345c68a448013003452580091489003e1f8847d076d003652280090082003452689c708f602d45d2800f104a2c12007c04108f6002405a800f0e6e2e9400680e11499003e23d8009016a01045d2800d149a229c0068a4d001e20ac23d8a49001202d42f6840912ee005c5d2824f044a003452689c7116222e44f48271109204d2007c041002e0034526847b1492002405a85ed08121c44724840b12ee38e46bd8a23189e250403c8ce11ace145418686d1193a02ac1278225046e2e940548db71bee37341df80e10e5e243c00d8a4117be040c36f8b1904b220b4501800f0c2a0cec08e401b8292134c021401788f6002405a8041174a003452689c7103e20941bb89e9135d00565018068801f0d34033400d802e29040048a49001a11ec05a809f1026293c40682cb11e20a8c4f4853d0a5211ac2f689770812064420e81fb0a36134415d400d949200240078aad039611ec1a4828307ea17b40068977007602b43ca82b910160142007c01717ba152403c800919c2359c28a8cb514922904020869b1af623ac3ca830d0ade1b44010847b016a288c1118ba5189e327400d8103015617b46dc86df0fe225dc2058403163207cc0078aa304b2297c026886b002900866b3869b1af6005c5ee854900f200246708515061a1b4452088eb0f2a15bc65a8a4908fe29ec64e80ab016a288c1118c4f0bda040c4bb840b08061b7c3f881f3001e) (ReplayFast.packedGroup 4 0xdc016828314ca0cf401982f508da11c40308a45003a199449981a500ae0d344bb895900fe236c4f888f1116e12743938d7b1492014c00a8a3f001615742ab87270ece17e41d786b3044e25d44b986a317ae1d64088887a802b290c03a8b6f161601cc323830d101e005200dc00d095d005603680148033004c00c8a44802f005c00789e9147e002c2ad8011000606cc1c089a4802f00145254013947e002c5208557000a292a007ca3f0016156c008800308e60e52005c00b000a292a005c00313d219cc0058825138e021c5d8875e8017000c00581a31489002e5248db9149a006c33989e9147e1c9c0018bc7003e11f423d838119be1a9c71c8a4518ca0fd414180010016008c5218c51007a219c331800f0006004423e8a3f0e4e29140118a43007a29344f482830ce608b40ea833d001a0ddc1ee837506e62e84019864716de1a040b5806105ea0bb414f88f100fe026401481190ffa132c0ed400f8422327421c80250eaa02e4010400b978e11f451f87270036004423d8c65008e002c52280010ce627a41c08e3919be39246dc8df7001a35ec32f8a4117ba058c00b892b0a9a01dc3a4888d00ea00d4009805d161601bc039803100b2085c1a68a03157a121402d800f070e059c031401f949a007c00c8a44803f000c1fa800d1482)) (q (ReplayFast.packedGroup 3 0x2dc2001c0050002293451f800b0ab6028400183710ebd001651f800b1482155c0028a4a800328fc005855b0022000c19e800f13d200040068a41002e0fd41b68283000e11f423d847108da292c2ae85610ce62dc42358ba1136600cc0308475059a0f141dc83b507822914024824d0382069a003c00106da001a006ca3f0016155c0028a4a800300140018e49001e27a451f800b0ab6292c66f855d0ac211ac00c847d11b627c44788a450002006c00980171c7200446fb8a3f00161574007856108d619cc0708db9178e319403e8047193a1b7c006802f0006156c6e68b190aae2f7c4ba89e908fa26cc4dd89c112e6) (ReplayFast.packedGroup 0 0xa470012000c0008a4d08fa11ec2398a4b13d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800080a040004040000000000000000820084004000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800080a040004040000000000000000820084004000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800080a040004040000000000000000820084004000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 74, 86, 91, 101, 107, 174, 182, 198, 205, 207, 215, 231, 234, 243] 0x804800080a040004040000000000000000820084004000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 99 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 34) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 34 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
