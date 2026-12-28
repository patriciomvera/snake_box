import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c658c7)) (.fork (leaf 0xee1d439863) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a453889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a899) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x13224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e635469893)) (.fork (leaf 0x108175) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea394718c5)) (.fork (leaf 0x17627c4d893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224447889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2cc52895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x14e29451883) (leaf 0x13b846))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xbf57723a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e634c59873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b22644a889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec5989b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2d459833) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14227c4e891) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb6565234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744a81d) (leaf 0x13583a))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45a8ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a62cc49883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b452825) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xc6d8623e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fe37c6789f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x105603262))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19623445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce38c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb255d2b8)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc4782f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f636c698cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x18620c21803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc357f23c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2944682d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5583b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5b036)) (.fork (leaf 0x1762dc59893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e899) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xba56d236)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x112a23)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744c895) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xca58d240)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722c454889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c63897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc54831) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a224446889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1c629c51883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc157b2f4)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2c45688d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ce39471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7)) (.fork (leaf 0x1762d459833) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f899) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb8569236)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2744a88d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xc8589310)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0x123896))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722644b889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xea1942a845)) (.fork (leaf 0x10e1b9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0x12a824))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb4561234)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xc4d82302)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 27 1 0 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1762744d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x73066)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844e891) (leaf 0x125643484))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xbd5732e4)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1422741081d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2bc53827) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10616f) (leaf 0x121812)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc31833) (leaf 0xcf597242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1722a452889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d88b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x15629c51883) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc05792f0)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd219c32863)) (.fork (leaf 0x17e2ec5983b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2744680d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x5)) (.fork (leaf 0x1762d459893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1c22844f89d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11b806)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235462855)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744681d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1722dc5a8b3)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc59897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xc758730c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 6 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x15e2b45588b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023846e8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10915f) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45a839) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c456891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x138840))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba354698c5)) (.fork (leaf 0x106a0b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1422744d81d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f636c6989b)) (.fork (leaf 0x13625449883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xc3d802fe)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1762744d893) (leaf 0x133836))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744c821) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbc5712e0)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x12622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x115623444))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xcb58f240)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 7 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x131832))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622bc48831) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e25c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb155b2b4)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3a472865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239454869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11e88c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10e1d1)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2c45682d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4888f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x4f01e)) (.fork (leaf 0x1e62d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f891) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x104169) (leaf 0xb956b236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744a893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x120890)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1422644a889) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023fc78881)) (.fork (leaf 0x16e2d459893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xb5563234)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43a839) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16625c49883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11f88e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x1722d4598a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1822844e821) (leaf 0x126645274))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11d80a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4d897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1622a453889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10a16f) (leaf 0xcd593242)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xced96242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c698c7)) (.fork (leaf 0x15224444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c53867)) (.fork (leaf 0x17e2844f81f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f63746d89b)) (.fork (leaf 0x1a224447889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c629451883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xbfd782ee)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2b45588d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1722844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce19431843) (leaf 0x20238440861)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023f460881)) (.fork (leaf 0x1762d4598a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1822844f89d) (leaf 0x139842))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb6d66234)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x17e2ec578ab)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc4b837) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xc758723e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x2023846f8a1)) (.fork (leaf 0x10d197) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x20230440841)) (.fork (leaf 0x1722d44c839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622b454831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2c45782f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239462865)) (.fork (leaf 0x1422744d895) (leaf 0x110619430))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xc357f2fc)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x15e27c4788b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5d03a)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e899) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbbd702de)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xcad8e240)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45a839) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0x104151) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e22c457891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c71867)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x134838))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x16228448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d452895) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239464869)) (.fork (leaf 0x1c62cc51883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11e80c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd619431823) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2444788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x87)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f899) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xb8d6a236)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b23544a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x17e2ec5b8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16a2744a893) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x120810)) (leaf 0x3943a86d0cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762b45588b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644b889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xde19c27847)) (.fork (leaf 0x17e2f45d83b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc7e881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb4d62234)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea35469895)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11f80e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7506a)) (.fork (leaf 0x1e62ec59893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227448821) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xbdd742e6)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x15229c52889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x108a0f) (leaf 0x121892)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61d439863) (leaf 0x122814))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d22a452889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c69897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x17e27c4d897) (leaf 0x13783e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16629c51883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xc0d7a2f2)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b45288d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b859)) (.fork (leaf 0x13e2444788b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x85)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e821) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb7d68236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a83d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x17a2ec5a8b3)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xc7d8830e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0x10aa13) (leaf 0xda19426845)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622b448831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11a804)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a26c4a88d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625449883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10e1ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc4581300)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c828))) (.fork (.fork (leaf 0xea15422815) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a473869)) (.fork (leaf 0x1822844e891) (leaf 0x125643274))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbcd722e2)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2bc53827) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10416f) (leaf 0xcbd9031e)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 7 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d454839) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ce38c63867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb1d5c2b6)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c69853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xc2d7e23c)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4e89b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5589b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4888f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5a034)) (.fork (leaf 0x1762dc598a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f891) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xb9d6c236)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e841) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3946a8c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xc9d8c240)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 7 3 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x202384688a1)) (.fork (leaf 0x1722644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc70881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xb5d64234)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e434859) (leaf 0x12781e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda1341680d)) (.fork (leaf 0x17e2e45b837) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xc658523e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e821) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d88a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc56891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a453889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xcdd94242)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dcc40a43f1851e2af21f7c3330773113420e43ad91ea23f456443ab889e29bc558439791360e5a1d2c8e711c62b221d1c2f305b20e8614c829b03890e661b88875072f227c0fc43958ce20e2c55c833307ce0ef203bc0770d9d0e46558844d071b02040d1438b8cee2d6c338434386662ae41938343156e29341c2438994a210921c2c7b1135a25821c0c831106a079a1bccab1035a2c040d443118622226c44a4371956a21c40b2887486db10dc367436385220a340e243618bde17c4558844d15710d7e14b829503890d5e13b827d03d90d267a88f6084af095c6d7434784ae36b21a2c2571b550c9612b8da88647095c6d342238446330a18ec22319810c6e1118cbe8633088c65e4301844632ea118c23119690bee1188cb285f308c465842d3846232ba166c231195908d611a8c96859308d464a42c5846a324a15fc23519210ade11a8c8e856b002c64342b3848230c2158c241185d0abe1208c2c8557090461542a98466303a11cc23917fd0a9611c8bfc847708ec5f8424384762fba117cbe1048608bc5e942a384862f3a110caa5044104965548124821f2a94087421f843e1ecc55b42a185d60b6214fc677167a19d2145c3e307de2ae4144c5eb0ce909d633d85d90c7909ae2d685af159109a60ff84ef107a138a12bcda300023692125cc990bc2326a124c07500dd008e126802304a9091e31e8b370c7508f66038c09046f13e45574235991608046464231995232ac091c5f70bf22ac40918ab88453326457e8c9a844f331430b8cc6844732dc1038cb8819f31dc63a8af9189502f662f80ce8017002c6388c5f0432002c11f824118e202f46108c311886002c120823318e202f46398c5718b2312c61f8c2f048e307a10ccc3515ee30da05ecc5f182e2ba460c400b849202f41208c33047e309411e8c15047230141138223045208c411a821900163d7c7ae8b948017002c5d1421984322ec211ac235177508c61188bc8845308a45ec422384462fa2113c23717ed02f6120823f046608e411d8c47189230dc6188c21184630646088bff17e2092c117822717a22f4c5e68bc1017a2efa125cbe117ba1612124c241047e08cc62d8c5d189609146218c311846091e6078c0715ca3022122cc4b186a2bc461b424384862ef40fe8bbe8487089c5e04241984e0814614423f846608f46094233847e0904119822f044e2f8c5f28bdd17a22f4c5e68bc1016a2efa120c23b17e508fe11c8c00847b08f411d823717e908f611c8c0284772fac0018bec84732fe40ff8bfa846f088c1198be6844708a41118bd6845308c41148bc6846308d41188bb8846b08d411b8f5d1eb62e4a11bc00b174108d610c8bae8467088c1178bd4844708a41118bc4845308c41148bb6846308c41198f5b1eb22e42119c00b173d08c610c8bac845f088c1138bc2844708a41118bb4845308a41178f591eae2e3a117c00b173908a610c8baa844f088c5d9822704523d547a98b8a8453002c5cc422784322e9a111c223044e3d5c7aa8b8c844f002c5cd4223975208665548ba480172a945cb400980122cd4005421580122ccc005420d80122cc4005420b80122cbc005420980122c8c005400780122c4c0054005800a2b640034207800a2b5c0034205800a2b540034003800a2b4c003400180022b44001420180022b3c00141ff80022b3400141fd80022b2c00141f995562a9c56241ed95522a9456141e7954e2aac56041c5954a2aa455f41c180162a8c00441b5952e002a0d8ca95001506be549800a834b2a2c005419d9512002a0cdc9f5001506664f6800a832f247c0054195923a002a0bec91b001505de3f1800682db1f84003416b8fbe001a0b3c7dd000d05963ed800682c71f64003415f8fae001a0a7c7d5000d051e3e98006827b1f4400341358f42000a099c79d000504c63cc8002825f1e4c005412d8f1a002a095c60d000d049e30580068233182400341178c0e001a08ac605000d04463018006821b17fc003410b8bfa001a084c5fb000d04162e380028207149c00341018a4a001a07fc523000d03f6290800681f7147c00340f98a3a001a07bc51b000d03d628c800681e7145c00340ed8a2a001a075c4e10005039e26e800281cb136400140e389a6000a070c4cf000d037e266800681bb132c00340d38992001a068c4c7000d033626280068193130c00340c78982001a062c4bf000d030e25e80068183126400140bf8922000a05ec48f000502d62468002812b001c24580048127001c24480048123001c2438004811f001c2428004811b001c24180048117001c24080048113000c23f8000810f000c23e8000810b000c23c80008107000c23b800080fb000c23a800080e70024239800a80db0024238800a80d70024237800a80d311ac004406788ce0022032c45d0011018e1ff800880c30c6c004405f847a001202ec2390009016e11b800480b3082c00040578412000202ac207000101361028000809307fc0044045826a0012021c131000901060978004807304ac002402b81fe0002014c08f0009009e0448004804b01b4000402380c20012010c0250001007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd4c55b435986b22ada1adc35b156d0e1e1c38ab887770eec55d43b5876a2aea1dbc3b71575173610085cc834f069c55841a983522ac2101c007040506ae0d58ab08dc70ef455d46e192c62ada366c965156d1b2e4b38ab68d930854548400980122a62363c74915651b0e3678aae8d4f257455b441f883e2af20eac1d51565075e0eb8ab283a7074c55942c583fe138a157c74b156508ee3a28ab284331d04559409f858a027c63f8c7518ee169a04fc6a7055e317c10c82af18be1a9c04f823b18a230e41558603047a0a94121864705462f2c56e8bcc8433312c62782190475027e61a809f186d1b060f881d88d77398c26f8e648d732acc3a18b630e8d1ade05880ad03891ad63ab84f70ae91ace67b868319f10cae19581c488db002423642898cf60a22356c38b021619fc0fc46478c8e2f7a157c2af18d118363068f268d57183479246a7855e31aa11ec23d1815180e3018c1a8d3f2abc38086d28d2f384413f8e128d2b352c3828d4c8d27398c4508e6480bb093402e824e8d1736240fa8d868cef35646ad8d4b1a9a34fc5888d368cd31bbc558466785ae2bbc17046618ef61d0232ec7550e850f9e4f283e71571196e09083868cab095456d82508afb0f941d945538166076224dc89d11322b221dcc83707070ee455e430d956e086c2198354856b0b9418282e085630fb409d83be83eb1dfc55981f515621e1a154c191031e0712122c30b061a09062858590847f17d43364235858e228455a4233956e0c9c1e4835484630e0c55c422983fa126a111caaf0dae2d5c36940bd8bae1b3a005c2290caa088c1188239194e08d415882a9001608cc11f8241190e31d46448c35048a02f461b8c770aa6302205ecc0f184602f461b8c77183215f205ecc31183e30bc6228c57017a31b2154c2a9187e0ad40678c5285630ad406782b118ae31bc0058c888cab089c668422999c6338432a822919a5195611c8ca305f60c74164c227199d08e61648655055e31bc11c82b118b1195664282af18d2317c6418c7715f631d2157c23918aa314c122823b845e30ea11cc22f05523102117c2af0caa196c11c823b0c8e08ba32dc23d181919563018c1c8c8f2f6c25d8bdc8c8b36540038d968c83373c0028dd08c533a5c4878e988c4b189455b8ef713a63be2312cef7079a3be2306cabd1e4610d4790460b9e8208547a142b39e9200247a542b1855231141598603047e3082154c2b10c1608f4154460b8c06307a304cdc10f9a370a303c1a3156118162ef86ce8c07305c2868c188c03382c70f8e211c22384c7028b1d1bf917fe25085708bfb07e42fdc20503d917e6251863e8bef17ac33945e5956e057c09e895c8bab10d421345cb8002172a2e2c81b0b89172e109820e8b931b5455745c78bbe1b5226dc2f505d6136c2ba439f9dba0e7c76f45c5904207e22e1cab702da058c4b0452d8a5a128424d45c18246143437581a28b7f19c408580e103f116f655b896316de25922ddc0f70202164a2dac86f156916be3668aae821719b408586708b5b0a1c14081ec8b571e0c2f7866c835b06b4558458995760f8c1de4435886a158c55b442388462af22c3c5490b0b1dec2c84109821204443374563949e2aba2aec5950a4215662d081f88aaf02cc18582da80bf09540118ab706ba0d5402f804303d914fe1e183cf158d14ae3e588948a4f2aec1e9813f0769029605080a5038914961a0833f03890f461e283d1158d148e55a887516de21da290c59501e6164228fc357049d14764388ab48a37257c55b45198b6e16e45644517935e26ac4d489ad03f216c42d98ac88a2b3b744d88ede8a2722d445c81f8879b0f3455d4511876a2aea287cab303ee04dc0e944098812073a27fcd4b0376353227dc4ed0ae113e62f881e689c319d459c867289bf22c445581f889bb26cc4dc8ac889b713cc55a44d999fa344a26bc611080d135659d859a89a722545a3888e899f2acc309874a899b2aec19983e3097d132e43c8ab489932aec19984c787ca12fa262c8951692224a0e8c1d11565130e4cf8b73134513062ea85cc85170fb414544bf87662aea25ecf0b04163c32254cb0d03a112762ea81e689332acc0f7843a892f0c9c21344959dba3b7c4df89c103f1124e47f840089230c8455b448f9c6a392a246cea304123a92240cf2d0901122e199841c89132c8421244878df22ac2242c327083d120e55c87c7026611da22ec45d1e6d120622e8f3488ff26ac4d48ac888fb14c42b9447b860a2b1a23cc7830ef61e2c21d8ab088ef268455c447388e6165a23ac75b0a5e15ca239cb390b31064e5588193155e1bfc37c44718c72044431b446f8bb607e2235c7bf1125119e35185cc88b329ac22c44638cfa1a0456443939dba0e4c76f446193d60eca22fc817167a205222ecf31041a3cca22dc4b908a111662fa86ee88af16445a5859288a31dec2978590888f1d6c2978570888314dc2b8443f91f6224a21dcab3030e073a21cc0ff022a07e221bc66d16be19ba210c571169615ba20dc10103f1106631b8b5f0c69105e3e2880c8367352c0d98d4c8827074c559439987322ad20e7c1cf156504d609a81e688231dec3a2440d864e2af20ccc1990d0218f2205c88b029e2242203c5f10cd9100e3e4888a8803224c5ba889087ff063455843fb8ec21d9c56443f39022) (ReplayFast.packedGroup 6 0xf9c1f6880c8f5f1ebc274480b87a600ec1264809834e2bfc0d44807830e158a402c7550c261d32401c3e7076d131e09d84c690030f9c1f1880c8fff1ec435347fd949a2aba10cc21916c21c623fdc61f0c3a079a3fcc13f03891fde27d87bd09461b5a3f7cab7159211fc4e786e08f731eac3dc872e8fdb277434086708fd71dc43c0847e8fcb14842ca80df0f79130e2618ab88fc7203440881470b7d186e30d861903cd1f861278b1704a5008e4e980228fbf186426047dd89e6167c2ba47db8a9223a4279859f0eb615d23ecc5dd03f11f5e36681670a351f56492892703cd1f4e55a84f50da6040c37747d1829a1d5430b82ae8f9f0f243d947b5924a1ed22b1c0a90ac51ef64d689af03f11ede05387588f6b1eb427447b3876a2c1c371432b86520caa3d3c211041d1e960c6818b8316071219ec33d067607121ecc21b07b209322b1c1ef03be04dc0ec443d8ac610f455b475980660544373474f8a820b123a5c8eb05fe2ad23a4cab30c261d54363474787922aec18f8588864b3acc74783248e8b39a473d47439c7e3962345ce3f1ca5197670b8e2c8c8f37b470046459bda381a320c6450c8118a66a88d668c4b35446b6460b9a4a34ea304cd251a810c061808d12844f089c677460399ae33ba2fec22719d10c8e66b8ce885a70a943a58e18854b0a943458e02854b17f415282d3064636e22fec6091bdd0a9623382a50e9235fa233c4650e8e35a2232c4550e8a354a22ac3130e8634f2189c3130c8e349a189c3010c4a3452180c2cd060233fa166c227059a33aa124c1ff00260d7c1244227856e089c66c4287829a2acc0a9865c805b07f4028802c8143242c189406f83fe028403a818500dd0a06143881f10520a042fe43178c3a249c10085f10bae119a18ac317062904a622a81288227115408943f788ca0fda117c22f0eb1090e1178c650486182c63e42b7845e0adc3018c668c1b18a430644bd897a1d3a3d1c6290e9d1e8676d8eea8f3f3b64775479d9db63ba23cdced91dd11e6675c8eca8f2f3ae476447959d0e0d1a3c9ce5f1ced1e467308e748f1f397c73a478d9c6a39323c5ce371c951e1e7078e228f0b383c712477f863637e212bcd7304ad1dce6ba82568edb35246ae476b9a92357a3afcd1b1a61002e0058d0a8ebb002c684475998ca0ada117c759045e30f23accc3918a10ace79d82b2863b3ce415942fb9e763cfa164cf391e7d027e04f8cf28547027c678400b813e002c67a42398546336a04fc75905920c7417d809f047232923acc2a319bd1d461518cdc85673cf4159445d9e5e1172306cf1f0c191d3e78e860c8d573c6435544bd9dea12f2314cef30979178e77885e2868f3a541a343459d260d12246ce91091a18a474e448d891a3aa23a5cdff0d1718246f5431b9b7e0c6a18ccdbd06310be66dd82f88c8336dc169460986461a2c3208db50c123712320c6411ba51a2e6ee8dde84af361412b42bf9b060afa155cd81055519166be82a486471d2419186451af61a2c6c546458c8a36623a4cd650e8f353c3a2cd390e87348c323cd110c4b33ec180cce7059b089c66a42b798f6090a113c60b044e0c041668c9d18f20ada113c2271991182e63186039872313211ecbcd04790d265e5823c85670d24159860b1e8d0ace1598f4e86930d24301860b1e89180e1598f4c897b12f478486251dfd12f625e8f128bc7178c78386251df9178e25e8f10868f0d1c3148ea0868f12347564345868a18a474f4345891a3aaa192c3250c523a6a192c48d1d4d0c6e18d83250c123732192c6411bb50c6e6ee8de686330c6418d86091b950c6e3208dd8863337746f242f985f20c643048dc8863319046eb42f99bba378a169c2d305f218246e342f98c823752169cddd1bc1095e12b82d30d16364a169c6451b410afe1a382bf0d16364215fc6451b3d0aae1a282ab0d16363a155c6451b390a9619282a50d163632152c6451b350a8e151831b013e328417c42a3844e3332121c24306320b4c15f8c9e8487089c665423d8556180c11e82a504860a8c32343398bc62aba196c33915720cb44948ab68e833c041f38f028bf33a3417a8e8a825f1dd42ca812f0cdd113e226844f0a562ae2083c2010292047408344e980021f9c3e387a689c707fc27484e28bef19ec2fb452d8cfe17e228cc1ff012e02040374497957a10cc24b451783fa14b2260c201098113ee4d489ab0a32145a20ec53509f5064e0c3819283472ac41bb837d03450ffe55e8a6d14d60ffc20e43ef87de2af21d9c3b3157509a62a786a504d11b5e2b98b410af11b5655786d716861b52294c4f5040a1c4445b8528884b109455e4427884e2af239fc42515791cf620e8abc8e77109c55e437f86fe2ae237bc6f715611bce3798ab08da71b4c55746d18da22aba39cc6d7155d1bd637a8ab08de31bc455842bb85762ad2397c0010f4d082e10589f88e5b258455b472b933a2ae2394c9a515711c864cf8ab8841b083453b471f800a1f9238ec99b157111a64d18ab8842b085423447198e8e2aca38bc74315651c5610285288e1721dc55a46f990e62ad2092c1230249083e000820e8ddf21d455a44d180061342104c20912410d561aa8ab68ddb080408342bd857a2ad2161c2c315690b061608ab48c1f081c30746eb83fe01ba373c1fd00590d761ae8ab686a7))) (q (q (ReplayFast.packedGroup 6 0x270c00181ec945f1d5430d8716945b1cb45aa86ca8a3f00dc28f4a2b821a19ca514c7c90e5d069e55881ab15ce069a513c2fd1015289647d852a928f184c208487195661ddc3a446a19bfa38746f486468a87150c43841898d42062455841818eea251a0bfccf719f205fc0c081ec8ab3167c2ac49f9843624e61e4824c842f085c12a4231824617d411840f189721652077c0ef01e22b1a491c3c9156e177c4e98636900b1dec40248b993a60eda242cabd08661212208c54908211e8610381f88f2b2ad44c986f886931e541a489388f2b2adc1a48ed70f4227e445c47518a5e0aba3a0c349124519061a488b88c1b0d2430645f98bf21e52192c7410bf20c92246c5f90919092e125875088cb244432042f992220be211ec24b047a11946b6431992220c623bfc9110efd0a8e12582a28473092c11c4227847a092c113409f8496027a152c24b122208f41524455849608f422a42d3847a092c48882d31c5917f611e824b0bf9119e125823d08cd288e11e824b08ca359a180c24b047a0c02166c24b047a0b3215bc24b047a0ada067c24b047a033a189c24b047a0c4c6a0475f80161d7a3d1c3490f4512f61a484bc8bc70d242f147998e821e623cbc7410f2d0d162fc8344868f17e4744834694431d0475a45398e823ada29ac5350a72079a50fc11f0dd919863308ab2943b04840d54a1b863e2ae250cc15502ae071250bc6771a3e34a250ac08f095a1572505c52d094619fc505470f8e261c3c0fc4a13955e1a64508c7010445283e55c81f90f7a1f0423b49e593ca12fa506c63f14172d5431c4a099c220a047094a0795760fb40a884be933723a44cd4a0580661f82501c4b913c62032500c27d006e094a388caaf09ea1c442d749ff98ee169c63a49fd986a14cc61b49fb956605340f781d693f33b9477385151d9e3b4a4fbc7b103f127d625087650c6d27ce76e89c31dbd27c655981f1013607524f7c23d04960b3435984d893db0f4c0a1827b876a2cac1db427984f209ec56344a7894e127c11446698de22d9433444c39572130c3e5847f13be1c72350c6a1155d279e4d8839d1571275e3aa8aae8ebb1eb428d400b84961d744f38ce502f6275c00549e78546002a0bdc17b19a51d0655d8eaf065a3ac2125c24b155d0d263a08aba847b08f4252834893af08e404f49d58a86141416249cd87c60efa4e4c1e5126e1b0a4e2c14702d6224a4e1c9cd139607e2287cab30136143a0afc15f08d126ee17782e29373150c2a381e6936b05ac0a3888c9367059409e8894934b29bc39d49a382d6051c44a403180621b9a063c0c701ba164a4d0c597018a16424cfc5a101a615da4cec5a30b4a2b2210fcab5043e266e27b851c93272d04265498d82d6058c37c498183f212bc2ae48f38f96269a1e6c3cd156d045636181150da522865578765114108ae115820e85ff0bfc4798ab492fb00d4373497581be034c2b7496f8a16115a4b6c67b0bd619ba4b5c10d0cdd057e0af871c92cf10ac21445bb8ec216ea4b2cabb02860f2e1e583b492c719ec2f4829e92c3142c37d495f810201ba4aec76112a608ba4adc3c1158d241655981ef1209254e07a80ff0b25254633d81f8929b222c47b889501ee07e24a3c67d0ce1250e285888a92733b5c3d088b91dca3b9c1c98ecd1da51d8607c80ed0b251b46557870109ea08ba121caaf0ec21bf436a422f955e1b445a986d2819f08bc0678242926f177c55749359be23812499cedd139a3b7a0bdccf702f633e2490c921156124c61cb84d308021f0c28081f8925f2ae41188b1b070d24b644f8501112124ae7608ed2923708fc2fa891a8d1b33dc3468cf88a27348469441859cc6144c73240fb820603ec3774183830606140e2492992861b0a408c81116e2204a48ccaaf0dfe2462344ccf70d1233e2491cab91d9e0e4c3cd8ed51dca22e2490c5031122040c37a491f912a03dc445491d83c6077456345cf8b9e173248dc0c70ce9245637e89148b7716ec3774919955e07942ec85c8922f045c2e449158e062b22489ce5b1ce101c603886ea922336c410e8db2921f2acc0fb8905829a073a480c3e30dc508b6116820e91f30334061859291ef1efc44a816b102d235646a8397112123ae0f8843a91cf1efc40b48d59692140c44448c985de0b62463c63701a218f245ecec511773b547724235846a07b245cc7a30bc6117435582c909020c72287c50f156522de2ef86348a1f077c28748b5830e2ac443e8b4910bd22ce38081f8915b184430a81e6915334a469f47b38f662aea452cabb07ca21aa205c50b1122102c20d859690f713d443d48a18bb21b0a441c909110522261cb81f90f7e2252441c50b0972164243fcab3039e2c0c0ea487d956217a437f86f690f3166c5a3859490ef2aec0a1887595760f2c28848738b3e14042cb485f830e217c558486990d22aea438c507058921be1ee83be90db13dc3b2857090d72aec0a684be90d305341f684be90c32acc0ee81e903a9217e2f4819290bb2ad40fc839709ea1c2a429cab10bea142c535866890a307e40b681630d4d10f6528843d1569213e06f80d30ae5213636180fb0b91212e4138823159121162cf84f10ae9210655b85df13a61b3226dc2f30b3e136a41fc755099d20ee05180a7038920ce3aa861b0e9920b61f383b6843b087c10e8ab49057) (ReplayFast.packedGroup 6 0xf4c1db4b3388ee2dd42344b31829205441d042e9860a0ba416d4b2f828a04fc1d0485395621e0c42942f185ce0bc2595cab30eae1ae22d6ce110b5a384a593c2ab1aaa35aa3ccce110f42384a161c26704a100a615d802905850aae3cc82aa88cb1e6423242bf8f320afa3b9c7990ee5095e3cc8256854b1e6415242d38f320b4a592c3c915752c8e17e8ab49643237c05d82d8963f2acc0f781ce963b02c402786e6936302cc29988668f17240c3f14601886208521c3cdf11c1618043c28e330f16391c3c78e5b059639c43cd8a9d070e1902289cd590cee1a54289432d9362279c0f6418b865a2aea012c73b0e7e00940c54a8d89622a3258dc3ab089a1caa58cc70f155d19d62f586850ce92c2e1ea83c90b792bb655d83d302860ed24fdcab313f62bb4482486390c62e145854b178f7e226c262410b89721dec0854b159c2220a47094b139aae347c3054b119d763b0253fc3d507921a9a0d4c9e70351220e4638a7f0c79219e441878290c7219c43186a6961b1fa425b880c9617219c431851a90e32ae438e8b850e5520fe34c8ab30eee21c45a8883e960712c4414880e96033b341b58ece95ff227c076889095fb1e0c2fa86fa95f72aec4808b0509992be61aa85e18bc22aba496c92d11112bde4268950949f12c433f86708fe71fcc2df4a31949e2ad20d4c9b1146100e655881f1035200e43034af3872e2b2c281840095e3185c2884aef8a0e1642527ca4f07312b3655a889b15992bae55d83d302861442271c4fd09c516de2ec86ff0cf6183a2bbc577166e1f722d8c5b10b6e12523cccd790ed235da04fc799013e2ba4676409f813e3412574ccf719f22c2c67248c9851e2322573c6a715cb2e1428d49a194de12fa354c50b13410bde17182f705d22b1a245c6990d522ac455e844d051e122a571c3c904260932412c9dd104a203a480c33312012b863548aae8a8315042a281e695bb222c5bc888c95b7242c47d82e095b3236c16c4ad79d9a265c7674ad583ea12e433844a9956612a42094ad385ea1bba475c8eb15652b0625c8ac095a319ec2ed863c959f00fc1144acd8f621e52565c39703f21f0c44a4ac5820215ba178c2f1158d2b0e17582e095831e0c11f457789e6167c2bb496f921225ba3b6cab303a22bcc0eb476b8eda1dac6a58d4d1a8634dc5888d34957f149439e4aad865e10cc21349f1830e27c24e3ca4d155d135e4f184d6922302a42a587168fff317c4fe80ce8fd7037c06485988c4f2adc340867d0c4e19ec1d281f9138e1ffa3cbc7eb0fc914e655b847f1592290c3964347868e14e217cc3470f2d0aae15582f885470a8c6824799813e341a29cc5390f31123629c8ec6863712347348e8086330c64488831b1bf52a5e18c8df694430c646fa448d891a28821a2ce8506892a4605b8a9694df0f9c55d445394de114c55847698ed22aba428caaf156e177c4e9884d0c7a1724070811910a1286e0468a90867b005419e48b5831222d23e9c7d3155d248e1e989228ea32acc3bd875083cb077c0f289370c7928560468a1493d72aec4f589e314361b8a4f6c9ed15752aae29787710b4616523d7c9250f5d131e2638aba90830f244204aa9907e2aca3a7c6a509de1d3a3e7c7cf15750ef61f383bc8cb72ae4226865a870b0e1455b4249801a0922018c04f0061297e19d8a5e8a2f12cc28b4543908e150a3d0c81f0b5a20a43d0499382c62ad40b589931319086610c8ab28c331a8c2e986190b991ed641c87b48e8f1d1c55d4435886a108a398c1890c2e1cc40e74221843a0882301c24b0c05298634e8a608cd319a4558452b81561baa1bcc1a906f22ae4536852a954f2af4292841e954b14941074aa38ba61b0a550cabb153f0f241da4335866a08aa54ece8306892a6e25c866c95232a4455b4a99906a141c200433d867a08aa54bc0b903892a56252824c95270c241704a918f7a177439645d78bae1732547cab9135a1f0c3904a8d8cfe19ca198c1f510fd0cbe1978331038929ce5578a730d85272655787690bbe29cc4e44a6189de2982545c30b05c517e605580af03890b2e2fc8796850b37a46f84031813204e4018428385060a14563415d85961a4c55a411382260572544ce6d150f288473f848c901320245584a858aea2cdc2bb49518cfe2542540c6b10d5e079a53fc12703f10b2e73182cb1cc929ee52386c894f30e4c24a8ab8850b38441428e128507384c1418e108e8b384458e8e12864b1d1419248e791f6239a53bc9030b211bd647488e08de71bd45ac86f2887b10f45574a758a6e13ac34e8a6094e72d942d7499b956234d434a88bd9a7e35521c3c53911790dfe4cd8ab480b70dfc02d83868cdf17ac4f1866f16c619ca538cab70bb6146a532caaf0dfe08ba22cc4591561298e421884703cd298642385090589297e14a8211045502960ab800d006602924adc03304990f1e1e3895a8cef356c33b8d351a7d297605786e6814b071405286e694b712dc30a84a10451145e30a8516882310445594a559a961c3c6a64a5384a22c541274a518a723b12527c4f303f128fe55c83e506fd26c61cd89b1157128f62a8854f03cd28ee286888a94731d543614339956e0ce43534a3791f6222a15ecab505862b8c15e4a2f810a01f45178ab2945b28b455b4a3595721ca45ad872094671d5c27b85709463)) (q (ReplayFast.packedGroup 6 0x11da60acd6b05552b7e26c8d2b1a7d22ee12a8adf04a5119e23384648c831e6c52888bb0c81304e3bb8962865b3b741968ede9823207c47345d78be6175a3acc04f01321d62525c5d90da9291628084008e9f292c5228ac88cc3079c1fec5070e9d0c563bd866116ce08ea050c06900c6097c03083f501420c541fe4c0f8c8e1972606c69b0d3a079a605c08b072e14042494c0985e609324b4c7b112d1301e55e828f16a918165578a4d0c092e5e6a58b971a9900263be8008914303742b747d3955e1d9445087d303f130163e0880e980707c405981ce9803128c2d086d697ff12bc427880e97fb17bc2e6492d921224b25fdc7bf1326203a5fcc28903f212b435649c386ba0d6421e89c297ef242c5eb4bf58f82207c4074bf38f86134a5f8c1630b692cae5598b4b16552fbe33d85d90c7d2fb62ac86d697d7295c5644be9955e29345f3c5df14e52f9605988ea8c7319fc251863897c70fbc55c4bd199ca2f42066c0cd0ae90b9e18382e705b52f8627b80bd949a02f25efc2ff11d20b625eec2a90e792f462fe8bd097b70e5c279852297b320bc46a4bd785fe23a416d4bd585961e6a5e9cb9703d92f4635984d8921b24340044b93956e1ec45c94bcf959a28c25e6c7ad0a3928ae08c8a2a968f1dec4c04a158ab228542568b470b352f2e6a58d54979315642ba4bb18f5a2d2a4b5c0c501ba19c2084c1090b5e04644b54ba3823216ba5d0c6d7094a2ec42ba40fb86e203ec0fc4b9f973e0b824b3cba11565011e2228966805f00bc0234ba183b607a40eb49bd818a15ba4dbc9b7137a2b222d5c4b90b552cee4098b3b102d2d763d6837e937f26fc0fc4b11903e07e2178c2f1158e095403082e293fb1f2c4fe481d8e021bfc48a881d03f127f648486ab8a1629ac56e44818d561202215cabd0856111439f4741887a29341aa438797422e8c1c34349974612341a48741162127be5ae89fd13dd19065d186408cbb2e8432e423d93fa2d7411e478d97421e32247cba1091d089e4fe822688ab27f45ae84548bfb27f42fe446793fa2d742334a2393fa2d74511430193fa2d7418042cd93fa0b32067c9fd019d13665ae84d886272d744fe83128ebf2d743af400b96ba002c68d8d3288bb2e8c22e4481974612025e3cba11c612f165ae8d1897872d7468b4bb3974238ca01fc03f04a9165e3ab86b517661b5a26ac4d50b2d25d64ba880e825704ac3954af984462be25e0c975072e07e40b1870a977f0d741b2873a808f011c3734b0f957a1cec587841e977b29b456e457b8a5e15642bd443986e210e257ac2d915ea0b8201fc2ff007d2eee18580b305ad2ee612d8254976f2ae42f589af16652ed60c481870d7122ce37f88b2805b00d40164bb3894a2ec617f824c816300d4058802c95f31b4c36a843d15f12ebe01a8b1c938717843614117957217ac4e18477022e16ba5d6c6b705ad2606297890910e626024e1c10d025611da169c2f310150a965ae8ba113fa0a9432e8ba505a50cb6196820513852eae5a58aa884071a0c101480596962012312c62505552ea648180f0974f01140f645058a0a2e623c5c5210f152e963a28dfc97472e8c55c8f2914da3caa5d1cf2908a63caa5d0ce271742389c41b8e2897432ad41498e288cef351433b49178256245a5cbc70503722ac221cc6c308721b4a5c0cab5105e23a43774b5d9a1a06246874af195760f4c3d94a17956234dc6a18a1694df2af4219828f083d05de0c58af082cf02a417982d8828f2af4147848481d7024c55c808f0f8628d43de8ab701d6059c55e8b81172e051c0bb8abb064e0f2437183e716ba2e5c0b38abd1576024c55c808f0f8628d43de8ab707920c9c3718b8102ee29bc14e8aaf04de057a5aec4b7101e242c5ae829d0f292d760af8aae94df05dc0b3879482bf2ad417082f516b903ae0498ab9011e1f0c51a87bd156e2af40b38b8101d605dc5d081e7020a057c5378b3c97432ad44188794969b2af45a6873c97032aec55c87c3146a2e0455e4b9f84be0952075c17701d62ae25cec8d31182132a5cdca511da92e663f387e903cd2e5e0b38177172e2ad44178794972f2aec55e8ab917021f0c51a4b818126023c3de89bf156e0f245c04b95894a09324adc2fd12b52e4e55b89ad0d9508ce55b821b04651fe60a287f881d71f0c0754b918c8e2e3e314846489bb05dc55c87c3146a225447a84dc97132adc10d8b88971b02fc2b84b8b956607c42fc887e971310cc1ae403f807e15c25c3c21b04a9296e29d87e914b52e0e1958a19076905b655b89ad1459051e0a3816d14692e06219821b064e0d725bfcd4b036e353245ec1b91a3e353469488bc96fb2acc0f880b310fd2dee0f8814303be026c0ec4177829e05dc51a4b7395721f0c51a817709a52dc6185809d05b50b7e185809d05bd223e4478b7f11192dbe1ea83b696db2aec19387ce96d7079c531872e96d30a7416b4b6593fa317c4ff82cc856f0adc4fe4ae19a5634fc5894167827a059c51a418983122b845594b638972242440c4b5f944238225aec4f70b692d6e3be8ac896ab10cc1938485161e1cea075c0eb01ce223a5a9cd630e6e35825a6cb2908452d2e35186a503cd2d1655a85b516f61be25a1cb3715750ade15b89fe90ef2aec193887696832acc59fc189083d2cf655d83c9064e1b8a59bc143166b) (ReplayFast.packedGroup 6 0x293410f4ccd88e2332e25087d4999323e4063863a9967015c1a08cb2948f129c0f347ef956e1fbc4e88ab70fde291c28d4cc78a0e222a615c40303cd26a64d489ab18552cd609d8b34854f0ae4153841e998b2ac422681210c0d2876558844d14391c5e3aa8b4b0e2d0ac61e982b09987180c359827699831de41204cbf93a61b8a2e7c5e70b9d32f630b84be940f0fb45038cbb097d1f6e29e875b0fb630043de4bad86162eb2538cab7012202542ed88830d4d1e563ca8a71072d32ee0a481c4997327443644cb780a61eda65ac3270dc532ce41d83a299633b341b78ece990b32145574caf9aaa0afa656c08d0bba31f21c3c2bf070d1cb63de872c88d32ae449385f308d10f9e1f38aba9957387c3c64ca9971e1a545574ca7816607dc398481d864e21d240dc81b103932965a886c699470bcc57a4ca181160612637cc6f1ce12246285889085f712e453b42b385f60aca64fcab30eae14f463b4c9d83121cf208ac115155d2bbe21e8b0e90fb2ac43bb869910f9280e3ac83a28c4b1f2c4848a028bf718942fd823c8a831dec30e87fb0a822bba64dc7f9076932663de87d5134d28560468a14868b39b41a24c9795662a4424c47538ea615d23c5c77b12061e2a64ac09d151530ee3bd8c3a992721c42f5839699232a5c7044c8f9cde0d1228cc18d0a31045627b8757022921f655885e90dfe21f243dc89f10f532360ff852496932d242434c8b8d6e2a2a644c7bd0faa11a2643c69911661b52641c7cb11f60c5c6414c8589ee1d5c539423f8ff608fc0f34811896220a44084c83961a079a640c18d07dd08fe25b8777047d15462a8854f147a1f5463fc7ad145131f634c88b30db117462e885cc98f704641cb431d816e02e42928aec85930b2418e4c71957217d461244d989b231c263cc5eb0e5531de55986990eee0aba63ac7c310e128c63f38a31173131ce01a852498e3182c32e45058a0a29da637cc671cb51b062fc86c09797042c5a3499b95722edc47f86b1142a21cc3de417f82fe2f2a4b5c96b03f121f62438b4910f91a1e4cd8c148d0b1a143438ac88e2b13d4281871486df0ddc1b7873c965b2cb420f4be1955e1a8c3ab8be098db1d5c3a84c6b819e0c8a634c5010b39319e70f8bc298cb0a3c1758af498c70e841c14c6181021baa62ec9b910cd0d267048e1f0f1a1e3c1a44c4d8552154a05ecaaf0d4602f258acc2d11862c543238a55171d30fe25c878312dd0d267028bc3185a396c1a44125824a0fd2612cab914d61f2c4384bb39cba39c21b3c36713850e460c683909627152c18a4a31947a2982346c89f11250e4655881fb072105fe69b8ab10d1a05fc58947738122022c51841a99dba06a476f462b87420b5a307c5dd0c1d08ae14c822a8c4f18ac0688626814b004400780a486331dcc18c425784ae0c623bfc7730efd117612b877e85f7117417d42c988ba0b223c6cbb30f192f165d98e4897872ecc72342a385462f1204fc09f17890afe6b882be9783340c5e147d386e21f4a5c1cbc115690e561ea839496f72e0c55d4b55989a2af2556caad15792afe55f8abc8e331c645594315862a2aca59bc18716f52cce5aa8abc95ab2cdc55d486390c62ada480c901157527c64f88ab29437024450d433d80220cf241fc1ef15a920f641e8c2486b3249c1ac46b196662ae2357c83f1565050635789270be61f7a087c5e1021d00b60a0802c88cb30fc232435386a62ada22ccab10d6214243bb8458984f35bc6b582bf184d19d63b7867498b712b42ca466784be199a62cc28f05de0b624dbc9b71dbd315e55c89af0bce2cca05ec0bd155d29ee4788a7a975f2ae4599872914da17025b8c0b51019288e51184648b030bcc5b8413982722eba2bfc5810f0215fc24d840098ab1ddc3a6c6990e990026533800896232c4461c403f807e0942629cd550c4922f645e8ae098a32a1c7368c4f9c9e395a61cc3970f7a30e40fc4a15811e28523d4c28f05410aae3d4870a847b08f41554c4d88660d7c5874c498f7a1ca2197c32f083d311e2808714988b13643044c4391f62c32620c2f505fa148a605c091181530fe68f8a22987b0a3c5614c3b896619b25becab3030e2df261cc7c30f621c7a5e3cab114d6142c3c185f50cd1230e70e8bc6917b17ec6aa417f89b2001445e817e8b7716ec4618520986f13bc28e402d815e00b261ac43d08661472619c43d086610e22fdc6951a6d175e2eb8464874f3b7476f849507520e9c2fd4bd39a9635340dbc1b717a530c655c89ad0f821ca23ecc25b11750fe63ec85bc82532af40c38b4c824b0fe409481248d1b34dc6aa8b130d1a29520dccd4b1a9a06e40db83569653123476a4629894a15c20edc1db03b1175e5c8862886b31a6c2eb435386b22ca41a94ba1865e172a48ace111c262c54588468d8d1a13623ffced5068a2942066c0cd0ae11d8e47189148e8b13dc2d187631741143e3ff82b70a1e312a350cbc70e8a1a821c3ca21070d0d267388e43153a395c1a38a89069130be6b782be8e331a643ab871884ef34045e1421784ee085a612c4ef184930b670d8bc6985709ac3de4c2986461362613ca2105560e1a612c69d13a9308e0b881aa98431364695495792b2255c28e4c1f8ef62a6a5c8c4d90c1519765c8865c983b191c3cc865c983737cc7024c199c362f1c7214c178f7a)))) (q (q (ReplayFast.packedGroup 6 0x1d945f3485b89ee23a42ba42dd921623fc16e4313856e092c67682771a560c4c45e8aae90b30bbc64a42c58d4a0b121e2c3c5076d17ee22a85fa90af34dc5114855936e3b723ffc9090a02225a3fece6d0ffd1d3627e82c48e8b23fc448468f85d627e22cbc7cb1779146e3f38a3c89b7242c185887288db1fe41e983be8477152411d405380a62af2223c2ff15e9014e5b68052874b07dc62643098612112c236433d91ea11fa04cc0990dcd0ac61d08bac84771de43a64057918e11ba029cabd156e2abc52685df0eaa0fb427b86050d4a014c5578755156e13dc3028189149a177c6428ab10a5e2f8455e83ed053a215c1c083ef09422ae4436844710aa062c1d240538562062c199833f06820d0c55c8859155e2adc3aa84f70c0a14bc029868f00ae0fb411d84db18161ff211dc33d07aa273c45c87450b2e05342bf823a85632abc3aa8ab709ee18142ef83ed197a32fc15883ed156e2af4557875509ee18140c48a4d0bbe321455883ef166212fa158cab9074a1eb415889f516950cf62978ab7149a177c28d833d0f5a2fb42508b4a90b3185c30d88b90eb91ff61698ab70bbe0fb43fe88b9029a0c523fec8c70ff9215e55e8aaf00a60a7441a882f1062186c179816705b2152c18a416d956e1ec40b647f78ab22a123f7c48f0f1d1a3e4e88a7a89db13b4542449d8026005c24e467985e60e8464a459b94ce243226dc83b19cd12761a08a0688eb20ec16c447189de181220ec7550bbe18f219ecab70bb626bc2de420d956e1fbc5208a70835f13d463e412792a219e2029cabd07da06bc53e8a8316a2236c46288d7024e062c199832706822ae455b820d16620b541d088b903fa014c3738c7f094a32dc3ad87f7083a12742de420d824e0c9c55b8333035e235c4628b51150629f41f6820d024e0d0419f8057067a0f5432a82630fb50cf60938341067e335c0d788db11ae049c0c5833315720c9c55b8c7f067a32dc646861a867b049c19383ed166a062c19e420d966a11d41ea88b9139e185c02b875b156e037455c87f70aee08341758471155d11d619383331572062c3ad8c010aee1ff2238c745149a13dc24d8ad2841b1d6c54a825508ea283413f85a3133a30e424d8a4114ae0464106433d956e2abc3aa85df0b35049e0d788cd118a235c1f68795024e12fc5b68471140e2cc40ff83ed197a2d443ad8ab709b612fc09d879500ae215c2bb833d15720ffc3fe8ccd126111c61f68cbd097e04ec3ad8b6d156e000455784f70bbe27d45a58604824f049c5b68ab6824f06bc1f684bf1662052409d86e30f2a32f446b88cd150629f402b8857067a2c3c55c843d069e302c238883b045a049c3aa8aae824f049c46385df155d049e09383ab0e7a06244288ce3187111c61f681af11b6235c65e8795097e04ec59888cd10ae015c19e8ab90dc60bcc5a882e30d1e11c43aa8aae88e311c41078259155e248c252825288e3281c0ff83ff0faa129c49884a108e11a3e0d783ed097e2cc446b8cbd0f2a04ec42b8b0f00ae0cf455c86e3069e302c21e846f0d1e1d54557468f918e177c557412789a624c444c85db0c7a1a3c09348579562337c557479587aa1b8a26dc3ed01ba04ec25f41af99ba0c9c55b833315720d040c5805707da33a43ad852f18022abc5f08a4d0bbe13dc22385af0d8606bc1478b31074222e40fe8bb10f2906be3ad852f18020c9c55b85df0686062c1998ab909b61ef43fe81f9161627444e7810d0e1a165c4ce81af0d61136e44f850109b631ea3fecab70ffa11ba36bc39717e607e2223c75b0a5e300455b838109421b5c2cf87bd10ae28b442c8855088d215e42d8857088d33a666e8341067e20ec673ccb7074533765b6852f05620fb465e8057156e32fc25f8b31155e2f842ef89f519ba198455887ad067a0e9455c47338a5e1d6c2388bec8b3718dc5578ab7149a16f428d87d70f5a220c280884d09ea1c8c3998b4b0b5e02d407f859a99c72abc2ec863d02321b52670c5d9190d0cf619e8c811975329627b860488df2adc3de86cd172611ba13cc2790a7e09525f6c75b17d9309e2ca852113512d3e2cc8b4f0b25015e02b8abc871b07ec1c64ae58efe309a538cab7145a26ac3f74a2995ca29fa4bfc14d194a1f423edc83b05e60b8a1d2cab7197e29342ef8ae680af29c41938ab7155e177c0c5821d149a146c1f688b90c2e04ec0a889cf13a228b41998ab90682015c5988ce7105e32ec0ff8617029a26ac52687550a92337c3ed8c0b156220ec3de818d074a152441786171506236c51484a703ce2d2c30c87d112fe25ec3b88ce0874b08ec3b8878109360e942498ce30995339e1938ab7155e062c10e8a4d06662ae40b68a1b145a1d54659852f09ee15645f080dd0dae2a143de839709420bfc280838118f5338e286824899c3126c2694c7b85c2242c2004a618a9e2982348c6d50c7a231c63d4127918e18f4565812702321a4424d820d1591337e2a48cdc94e32db45384aa38d462a8a66ec6990ef21f42330c3810cc129c610e8ab707da32fc55785df149a1a9c28d8b851572184c3aa82b114e2231c1cb8be109ee27d4302838109161be266dc6990ef20aba65dc1511975331655881fb1989336677685e281bb128c36b80dd14191fde3fb84fb09e62a1266bc2f319153356222853e99a31124221853e999f) (q (ReplayFast.packedGroup 6 0x2a8e5518aae99d3073455d83c907692a7e54f8aba996b0f9c16849cd86662732238caaf0eaa11c24b5c10b12d532b63bd854905f5321e03e808319032e6447d880c98f3044408c86d898db185c25f45958a42165406f81f897fb22b45fe4be383da2e3a40fce05185a207c70941ed972e07b25b0cb610c692e1e3f38a7096f724246604b5b828a25f25a4c9e317c62aea378c54912061482243c48719f61bc25a0c45316992cd655d83c9196928a61e68a2883db1a5452a8ab100062dfc0f64b2d895a19fc1c5430983e60fa418449c1938231e2429c189030e214a38ac8b3072e1c540fc4b25957a114c535873f030e2ac2287c09f054608e41258ce50a1e334a03dc50b14d601ea2c9c4b912121e0c285859281df0c3c0774ae59cf20a3c71c8ae4963f0b6c48586aa842b078c10a4b1583ce1f145b54b0983120e0a033cabb06821eca032c6bb000608d2024c04900ca019c563441383ea1ddc2094a7b872e1efc4178a7a939b0f4c4e6494188a61222494c9411251121655e82a909092c1621e873a87d72af41548a6c87bf0f7c1f58ac694272abc2788a12954b0d041d044ab851e313224fc49f095608a2399c08515e21ecc1ea861b09421cca4b7c1cf163e25ba543c80d103208a413f8ce892df07d44b78ab0903f30b458a881f1c211ffe3ff850102021662536cabd165a108a4eac5b110a9259e30d863687772aec1f28333077524be0298aba866f2aec19b84be91972cc42644859851e2162194cab50a7a23a43ab84f706521ad2203c4b913c6101a3f9c4a50af1114e2298a6d157119d630982890cea2d6a3f8cad3043a09322fdc53111fe11ca07bc10101ee2d3a2bfc1030f7915463b4875703a10a8e1518cf7013e08e46698b0919f1056e30b815a825b04b42bf43138bf62aba180c82f0aa104961f38124847b08f408dc3010625011655c8ab10236069c022892e8fb30c045434773812a32b23a9c7f10fe51d366438aae8e2f2af4147873c8def1a645a0449d893a2aea379cc6d1565175659a8aba8b47320455e400993c200222a6c0930ee502861f380a087eb0f9c1fa4489957a122439e44e58de62ac204bc297170d017e04b805e86772ac45a486f684570cec11543fd906a0ff211ac2351cc511a6559818712cd10e62d1875287571ef40fc87c314690d8610887d90f4d0ce6272874c8653033421c42d1957612fc58286e283570eac2ea410585aa2304168854d020a2aec38b80a9017202dc5428339157a14941b08ab9035633d459289eb065106ae19c88c1020a234c55b81ab156e11a41b08717015204142a680b701722af419c801705aa0b4455d8525119610f420f48cb95762ae44608ab71196234c552446986c22ae438b80a9118204142a68a850b42167c3de80b701722aec55e85250672000416a88d30312071c0c38aaf097e2ac43b283e713aa22442b8843d017e109c0f383ab08d12a9655287cd150a16842cf87bd157e2abc1d587650ae202fc54a888b10822a9e28387d48ddb2c2c1d58abe86c31c5c55d8abd05aa26c4558818707dd06ae10e8211156a14745268aae804f203c30381ab004e1e821a7c3c90dc50ca655d8329119612e4592836117e617dc109855917ea095219cc717016e02e45bd8aa70e2e2a4405b8abb143202a405981050a9a02e416a834f157a149415484bf157e0f9c1d58d0115721bb463884bf07ce23045428ab91a0616842cf87bd087a0ce42f088cb11a62abc3b285af021a26cc2ac4d038f9621c2376c6ed02461f2c4384b7b956e2c945bd434f869e2dea553c717016e2aec05c82d51a0606245534d038e2e2a4410081050a862e62680c44d10ce2ac2673cce7156933fe4bd8ab88e2f2acc309871699fb2abc5a58c4d0d8533ee0c483ab0e792ee62cf8a848e2f2acc2a688db0fce1fa438b8aae92871c5c55948f594d6250a2edc2070d7510462ed8246820b236c0828ab30c261d6c20845cd943212fa1b0cabb07921b8c5bd82131772172a082c0b7017208dc16a82d10fce1fa455d8cfb156a2abc2758b9904022a4410882bb19fa1e9c3e68105157a10cc55b87d5157226c4558818707dd041667e85d3115a23d455883610312041455e8abf16660e0c1d58b0b156d0d8655e85cd06c2061c39e4cfd8a4a2af2076c59f01da166267dc4f7155d33d659287b299e72acc30d871699e3024c2c24cef843a0aea11ace6502ba08d2675c7bf101e207c12a45858ab207e428085988a8b12cc2a2858499d312941274ce784220aea66fc21d1459337655a82ef00ea0aea19ac2110669335e1e98a5299ab29ac2818adc85bf0bbc16f4ccd8eb6184c5054c858c262b42572ce4f15c931fe2258cd498fb2aec0a48341076531ee55d83c9064e1eca552caa503892e1e03a851893a70f245c3414f829e05ac407447188e22aba1e6c9d3079931c655d83d50769313621e8b0e98531acc13b4bf38c2e0ed25f6cce519a61acc61448a7914e22bc5644be787561cf25dec3e716792c2e55c89e310e12a1e1898c1494f723ec2624a7191f6105a4ebce6f150d106e11b89d70d8501ee47f840280e3033420d403f8caa00fa02fc07b00e100a6014805e94832ac43bc866894471dbc3be849a940f2c0c1cb49b7909a245c0fc48f58d362ff2289cd29142e351428948bd824617d430348979572278c6384891955e) (ReplayFast.packedGroup 6 0x221e11b84ef1646339a442cabb02ae1332341cb4b181a2af4332cb7d156102b60568a3b0dd5194e285888c8ca32d8431d46499096294a195c32b10e9120e29e8a32877706243798aae82f3221c442405b949e2d64546404b966e05340f7809b03b227ec309804b126e1da40a686530c7a0f341dd8d00809727ec0a6875900960fb40298ab5012e14941d9404b966e27ec309814d03de026c0ec89370ed22abc3ac88fb02f223ec5578759029a27ec32486830ca6194402587cb062e120c3e5814d099221c402d8b98890720344158053076601fc55a41798c7a0f341dd8ab90f960c5c0bc8665101a2e646468c7082f32abc55c831711f62f2c53187cb10e2016c64187d509d2252c241407f812e149202dcaaf03fe1a9429284711a1a2ad2025c1ef029a2ae41f28121066611346628a1d02f2196c02d807f00962e9a687c7690eaa0752686c4530911318618580b3051e0b8a45bc3d507920f4c55b8765116d2c6604a8b188b8f2abc3b285c68307060c63049df843a23d23c0c3331175166e4ef87811506166a486c77b1506299c48643c587ba0f12486c9e11219167625c859c80bb00ec1e982f300b9342e0a184a89a071fe41db4d0193c62ae267ccce50d662a9a663c513185d31d610e8c0898b70f342c44c2983162eda21fc50d087d2fb63d2838297a32f443054b6f96de2aea5b5cab70f2a177c43948f59732278c3e588fb11ea2c522edc7c916d508d62ed823497cb12845064bcb8f96278c5864a3799f2398a3c3c7cb146d1e163c28787174a38225ddcab914d631d43764ae792061f1c5cc880c9583278c5604323856e0c8a3a0c7410e152b96285859d92121672570cabb07a60eea3b9c75709ee29343b94741843a1d02315c1390c551c6629e871882ff05fc60a46f5905e1bd2553cced04ed1b2e3658ab689db23a429b84ec948b2af41478422943f062c1998a34936b2eec14c82b0928f251c55949a987ce31b24c0c0750dd5225607a80ff08e511f62ac847c83e707a40f98ac690e72b9c55b475d956e24943ae47bb87ce2b52390c3e71535105e48484170cc11c6e559877b099d19a65f28ab28b6f2ad441784ca8b5323ec3e2888a890f1e0c28584868a1f1eec3d58b6a89a319fc26845058f06142c33444b59a8635621a4c5e90b6d010e5598ab9157a2aec1998043048226c45584241957a061c45d40bb8f060902021cab31576010c55c8155038e02ea021cabd1566010c0c389b11561010e0218abb15722acc05dcabd066602e44d885e71561010e55d8ab9156612d41f28ab50d26393c1f18dfd1c7202cc55e8ab3031e37a46b1850f00162aec55c8333076a0f4c3598ce519a608e467682771a5e1dac22e8a9f1d762adc7768ecf1e2e317c0678bed1a5619dc6178a211c121e1405480bb1362312c6808ab11a6e27fc232873d143e2b843ec8df305aa39e457283491dba24cc0218a08896b2af455d8ab9066612fa093c613024d12be55d852510d10dce108880a839b2aec1f685d48397062c09183730e4107060e085a91351040e3de89a918b503f63bc850481831d6c5578b4b0bbe13ac36140a18166028468188a5157a340c0508869121212d46748ab7039a152c55c87cb13ca0304147829d156a2bc425788950e35030655c8d03039a028408189e5076a33a40e584b50a961cf455b886915721f2c4848abb15e212bc3ad84b9101e03f406080bf12462aba38dc397148a07e2081cab91a060284434862481fb2ae4484845301fa30c455389b481fb114c3e5890903f2260428087250e36223408180fd044512be2578541101e1c9c38d80d301c228322a0c08f095e1654407438791fe1dec31282fb09721fa43f385070a82101c0f340a181662af44d88ab1096a340c6748ab70396028445d844d156a1cfc1dc843d159a2d1a050c1cd1a06152c3bd8a15157626c455884b519d22adc0e58ab9070e122422980a111fe21cc0fc87bd0f8628d463189250ff61f54288875b0942248c55740a1957a2ae41d98abb156e0a3c30982eb155e0b841da87570956248c2ef80a1094a331c514438799d22adc55c85151d9a3394151800b18be033c1258ced185234bc3b589b1142e37a43bf84b50a961dec50a86bb13fe3c5c7768d371a063aec71c8bcb1cf202a45768c4b1c9e334c5f686b315c234141c34cc7843a094a5e5cab511fe20bc43981f9112b1f0c55a8acd072e10f4592889491eb12dc54340c98192205a399cabb07c612fa37dc8ff11e91bb60fc88b30a061bea25ac4b51a0607342a580b309721dec6878878896b02546818ce9156e072c55c87cb198e2af405c80b7015202cc4848d0b1a1a24943ea8abb096a17ac2a08bcb0dda0a3c3998ab49a1f2aec309877b012a024423088a512d534366858ce9176e2ada685c9e31571331e05989090a0e116a631c847198d2b0e58c85ae92c31de44b048bb957a113424445e798c62af212cc2eb06c608443d38ac304b222ea2e8c5e70ba134261ea82468cd719ac33286b0988f267443c44f389e6311a5abcbb703f122164428a348d971b2c5ab86e091730fb445c4d078ef62852682cd1f0625340e05c80b71576149455e4cf9914e3992674c0b719d202e41958aba8f1712e43c543d985fa00ec1ec457384aa0bfc12884a50caa15ca67bc4eb0a85311e2cf889f188d08f668f86b30479))) (q (q (ReplayFast.packedGroup 6 0x31b617f82eb0a3919166f9864498770bcc23a4aff81162bfc1cc46a98ef21aa2157c43d14d903c625c82af01e105660ac8ab2877f0f4c1df4bc39956274c3c6498785e6261a5e0c6b317212e966338bc313a72e9470246298792274c529874b0c512cee1f386e2960b14bc2bb4ae9894610824dfc77b0c262fe21a7c7690eaa074218fc31f07c60d3a2f0cab70bbe29244e88872846717842ef8ab7086608ca2e8cab90e5617444df4add99122ae215bc2b704ee2f04574832285b7242c16d4a419a3e2abc5938bab0d2a34dc5c84a39887a108a2bfc453131e15fc44649b19a22263a4c8c8fb1299263e229844d0e51262e4d787bd072e13d4204496999c621340fc87bd12d1261e01b87e09287317c4ff85fc926f09dc0bd80ce8d1b2e440bd860a8bff242c47f8d12898f1da449b85ae896f14043464409956a293437c41598eb6133a072c61f187501f64c8807d0faa261c0ac8ab3124a186c2048c3a80fb039407180e7157a01f4558844d02b22acc0c5823f02b2039455e828f156a039c2388ab2847f1cec557843d0bbe28e203ec0e5096e05645598927124a01f4204823e896f14243ea44099576062c1f284c70f6631b41ea8409155d109629a875b0bfd10262ef89f482b32aec0728943156214243ea81fd02b2062c55e84bf06f60ddc638894315622294204818f05520e841078aaf084e08741a8843d0bbe21ca204cabd01ca26444938987124a062c39e84250a1226c43ea823f081212dc0fa843692872af40c588a501ca14344c88987089a061c39e8299053617341be85070faa12dc21b81f50dd2181a42bcb19142d060e0fe894281cb039455d898f1316062c42b8183156a263c4c5890915b9215e559822b156a09045588159076508ae4848adc83072aec0c5898b13222abc2458abd051e290458787550bbe0db45998c4d01ca263c493898705a231b437184bf197e307c0a8818310e6087411589090c6e214459d888b017e04d240dc32317210dbe40d88b281cb24244c7898b11160dec55e898f1316062c14e80e50f4e2b7455a40e5957a0a741b7818903160ddc5828abb07ca249c4928857155e03942ef87650d85215e3ea81fd17ba060c42b8ab299372aec1e98c9a994b2abc27b8a4d1121325669f8cae8f1715243c540cf819e09dc5e08ae918d51d7e68e8cf880cf1d7c0334c639bd2012a09bc9ef16321dac50b813696d72dac55d42279a3a089a5e1ce2117852f167108bc48f1b38843c64a979c3e2f123c2ca970f09305654b8e0a944328843c24bed9442382a15fcd57057d2eae6ab8c1485470a8c6964b1d854634ba005c2a30015027e04f8d2c9633027c69749ef813e002a304c9ef0c11182e4f7860a8c0727bc69542b7856e180a125c2b70495033e0678602962b0f541f386e28a1f143c0f3411b82363412514ca29156d25fe0a9897e95cf340c55d4a3b973231920c1cbed1579003600681828ca7303451d432b86562aea2a0c90b0ca502260448ae68a3702342a040c180fa030207ec51b01f90ca61948aae95c32e6458a4a7b97562aca189c11b062527066528aae92d7325455943c5878a2aea1ddc1870775207640e8aba8b53210c2d447198e322aca390c3e50e41201e04a8a7a8ba3270455c431d863a2aea271c83509c500be0578157005d158e49385d087bf23fc63143a5811a2c62157c52112d5095e14e8a63194506ee5b68ab680cf1dac033414b83be342a09bcc2f04ad019e66382568097012c04f82a30472092c6728cd3019e317c09b8d1b00ce2acc3ad86130ef614bc1578abd0972296c55d813b15c22ae44f18aaf0d4a1a8c5738b4a80cf2af455d8139013a0f4c03383a2826f012c04f824b0546339411c8cd3019e317c0a5813703be2af41d28abb067e2bb2025c00b1a3e34b43b5845d0efe358c6b08513157a2aec3ad81bb155e12d40c38563019e317c59b8cd3047233e40a68b6d09922adc0c38897009506ee40382f301520b6414d829914321ea455a82e7163a052c5b683a507460aa45578ab703ba078c63e8067096a13dc2ef8a4d07be31fc08e8be90b5e06ec0d34b1d99f208e46698b37158227b458e8ab0900f317c29780cf0496330c67c8cd310ce201c5584b1d912e2ada0a5c03302962c7268ec0cf0495158e1258cc319f2158c6694d1b813e0a8c11c8ce5039a334a25acab11a6a1a5425a4afd8a1629ac57e45fb8a1a169c2fd4d1998161b5a42bc23f1561101e30e877b080d115622a88569a2f37f470286a09a070f4c6814a8d93c62a324dec0c31379345650680c3071525664ac8c8c919f242c4678d1385e60b6a4a6c0c9129932a64f18a4f051207e2014cab7156a086c147802890af32a442b423f93c608fa688c0f50f7934060fa81ef04312b0655d832715d911fe01e8c0882b305340ac8ac08383070423f4b458b6a2d1417f82e099cf08741694cc595760f942ea4c958a921c6a646c03d007618da641cab7149a1d723c0c78115792ff628588ff11151b1e3638b51055d205e1f383e3102d2f765ee8abc826b039409a487989661dec43c4ba789361c1c1cb4b618e0e126a064c0c9101914162828ab096b32abc27a8be88d431a846164b23802600341b182a08af71d5c27b857a9477079c2e98bfc8b9b173455d4a33969611c2461c3330851191e61688c3174a191a50ec2f31929) (ReplayFast.packedGroup 6 0x3f212bc82716f6152c3d440fd82761f2c65183bf07a620b4612880d0be603f2056c567156205042ef8755013a2ad455e828f121212e43e58a6b0d321d646518509105602b463e88d9147a100c00087af0a1a071466e8981087a064420285c9197a1b6c36340ad95621a641f882870ace2af425c8ab5051e328c63d87590bbe1d5417789090f9629ac41584bf16de062c19f852503fe01d44db89ad015a095c3938a13110502b60ff821910660aa442180ac8a13234c2848b9884af0fc45588abd0282177c3aa89090f961a64517825715c21b744a785c88acf2af455c8ab50acb0ccc55883e507e21d5434c8cbd047624444644561957a1d5434c897f09910fc655885610ace2ac42b286fb07e212e45bd854b0541159e55a89fc848b0bbc14788c905c2152c12245659562159444b40e18f962af425c809d14d60bcc3ac8ca305b620dc14d8299154a2cc44f18c25101e17b463888d51936038406985df0ca1159637d8abd1196328a2b0cab90df62ac43e8856111be2ae22b0c4d505e6152c16c88cb1579135655a8a4d0ef2142c48486a909aa15842b285670ee615ec1cb8d3091bf2ac43bc86fb11be152c4648abc91bf33b455e41af812606ba3e8cab90df6328c4658abc8df7235c55887d10f961bea3e8cab1157a237c34c8ab90fa21ddc5584391956204841c84c5791fe209a36ec6db0dba222a284c509111526de4db86cc86e71d6403f852706e5209e2a48cc081fb03f45cc81ff1a4916561e9803b027612e43e588fb157a2bc463d882d0cea294c513807f101e208c5fa8827043a17842a48c8714ee16542838c57173128c60a08a30898706d42614baf8a922dec55887cb11f627444e78797190e2ebc53b45c5832e17142808b4e990f1dc43cb81b50e51268e64a87b285272ac40fd87590bbe1d5455e807f012e047458386171976000414a8cbf13ea18dc2b58cfc823b2ac42ef87550f9623ec55e83b307ce20ac4078c870fce33d46388b4b076a3254149829506be1e94100811d1a1a2e644d1888b09d614340d687390e1e128c699c0e10c6932563aa8c4d0182275630d88508b672ac469a86951929120e47484828b6327542d985b09a0b2af41478d0497e3203c0a78bf099bf086c4ad4b77803e24525adcab7174a21344ad87bd19bd204e4078b771025013e0278b5a92d3231c4b44bc180161dac68f82a2820f0d040834b9397822e3a1b9c09705fa0dcc0e243f9956e29345c987bd07f134c63d885b499c327040418b4a952f2dfc50449d3952e274c5e2458395ea160c17f8a848da71d54046809519c106de0db86d29a5f129452946a19be638143504d2d9a56303a00fcd4d074a352a00ec01f003a16b2695c08b011a245200dc093012a245200cc019003616b2693cde90ae1349655d87590a4a2bc2691c4b30cc1139e27e84e70589348610e85388c832a7478b86409a17024404586ba99df0bcc1d08474877f0f9419983be8853111421443bf82760efa676cabb0fa215f40c4869916620fbc55847d195761f442be4c8b8c8e390a624c0c303f124de676893694df062453748e19a6e2382616c401089e170260bc327153d261e13e898698232adc52687ad14592fae2168445148901fe3ac807e974b2adc4268a8a960b1b5434a8cae95171ef442046d598421b5253ccabd0666179a0dac1b517d527e66168bc4936f1b2c21e8cee936320ec62c481f9be2207a223cca3088d24e6297844689d3282427446d59a6e34fc36a82be8e970bac645468f8d6629021b3cd370d1d01362e5804d06cd15c66f8874a888f111c2b8481f9bd2207c3598b9080532adc19383c9005123866108d0a911f308462248559146223a2bfcab9123e3122062c9b10afd030e06280c28fc31b343eb89b68fbf15ac491474b982a2e92347cd1f11521a3a386c8a304111b5668f8b908d1f1acc520457d95760ccc2be43cb95760c9c1e5467583162bc20e5c7bd0395030e0618578884b249c3ef42bb956a086c21982ba810b358c0508d608073061c01c40838106021421242c3864e0ccc60b8ab683070a3c1758a8a80432adc010868f156a23a40ab8ab5156620bc47d853d05862abc0ab861703061f9c470465d981e2dfc5cb85ac89d307b432e42c382ae05445578ab30eaa2adc1e48939157a0c9c010861714fa1b8c1f382c313f21f841268ab5043a20bc13387cb11f62c0c46d88c51822117c42e8823104e176414486750e1a1c8c36a42c38e96055c5598abd156e0c9c1e486e307ce2d440a88aaf0eaa24e401081fd0c2e1dec4b58a7b05121a9425c8c1f0112099c1618a53043a2ad441c82f309d22c144c4832a887f0e5c21f45b9872e28922d8c5b114f216e442a4d1b942e144c3578d209a231acc61086b31ac22abc3578d371a1734fc520493982ae2af455b8327127229bc55b8ab30a7a06240ac8777180e2ac249cc15715722af4010893902ae2acc3ad818912d524e65578ab511d220bc55b83270d5e2ac422683ef0712087c16789388f8f11242218ac6871b1f1c064432b965a1b5a09fcab30a920c52009c38d1561003e55d8013001e04fc19542d585aa39e225ac4b51a42144a5f6cdf117d934162198b0e99d333a42a584ce9a072cbc13d4c138c26304a663c54b05b1330e0c88a1880532adc55a843305d600a2083c00f0f4a041a644c6b308c9)) (q (ReplayFast.packedGroup 6 0xf545b7824f105a05cc0b7802681ef320c30d805681c320a45884079807a31d2030cabd006202f419f834110762ad4177828f05ba12e403089b1015a32dc29287a5049214342c34061957a01841e98ab5027603f43e58cc509722424416880d05a6084405e80ad06820a3c2ca8c3a80c32ad40568c0709722af42ef875501fa1f2c0188909156a0bbc05e818b015a0cfc1a08333051e30ec41d80e10b36047403087e915b2234c46087e71696340407b8079102604d421e8a43149205244ec890912ee04c430c826b0282079a0a4c9b70dc208dc10e8543057a2e64679861b0ac610940c388c709be30b209ac9d91212106c43986cd0d9208744d58c2712ee04c41608771098609ac09a40f78fd21f9c5a5833f0bbe2ad40c585250f4a07fc03a8249173226dc286842512f61e1a030c11d006203f455a828f017a0d0419f8c3b0b360bbc41d82e301c2177c3e58909031602b4415880d07e603dc0fe815100660edc03c81890d462d2c53187af04a6018441481310d9a290c5248a391096001c63f40f7867e2ad40c585250f4a01d412489b70a1a26b44d789730fd603dc0fc41418a0e166209ac8a7041104c63e5890912e61ffc3de40798066177c3aa8ab500f229242f0821d04a620a45ad40798bbe1d5455a81310d9a26dc3708a43046e01e410e873904a61e84384884a826324244d785c50f2d04760188ab505de0a3c07080bd067e0d0441d8c3b0666177c07e87cb1212062c05683d5139e274408e87e915b21f9c5a582871a0220b440781310066294c4118c87175e061c10c41318fce0ccc19f8909031614943d281ff175e2e6430d85630b8904762cd80e10f96242455a882b07e62dbc0a88cbb0f4a01d4124850d169e29dc0cb87710a722b240da821d111a22bc16040fd817a2ae41998abc81ef03dc44640e18a92331a05ecaf1157a2db408e80bd00a6038407e85df0eaa0ff4526875d1696259c05f8624823b02f402980e10f9612e407e85df0eaa00c448483fd149a04644f1880d16da1d7430d896700ae02fc3ea411989ea140436c80ff169d03860568ab9089a03844658c9c81c302f452685df01fa02b455c83e50cb60bcc3aa8613191a047408c80e0823b0f241a6824c82331ec44e586a6817b2bc455e84b90bbe02b455a84ab023a03f43aa82f3017a21cc10e81190c2632341298ab5051e127412e82630f4e1f6a08ccab5015a12ac07e80bd0bbe047443987550c4a04c408c86a5028104660568ab5095603f405e85df023a21cc1478625026224243e5811907ce268c4074119815a12ac3d985df0eaa213436185c912121f2c07e8873197a231c31b841d10a22e9405f8119101e249c4c281f9026a26ca08ecab5051e0bcc537841b057503f61ea87b2817b02b455a84ab051e177c3aa8ab907ca2c243098cbf0d8615ac31b407f92122052018cabd00fe02f467380310276293404e80ad05a60bcc01d83d3198a014c1278ab909721f2c1b98675105a03f44078bf5101a20a457883271966286c41788c110b903f647d82da817b02f455e40e1918e213467181f8817b1d64179807f00a6177c3aa8a4d013a038425c87cb017a2cc455283a113c631c410080fd0d4a320416d880d18f61d740a040fd80fe014c3e58759154a278c25c809d05e6047416d880f166231c42ef8755149a31ec1da875d01f902f603f80e10f961d642ef8755149a02b40fd8909194620bc3da8149067e14941a187a503fe020428c861b046e01dc53985af017a2d2c51e8b99093e1c3c4048379035a114c44f81ca8293038403f8ca318f61ed441789090f96177c3aa8a4d015a1ecc1ea8a290f6205243528c9d19f6186c227891f118e10744318ba303f10526070807f00a6328c3d98c7b0f6a1f2c25c8755149a0524070807f149a014c6518c7b0bbe1ecc1ea87b512121f2c25c875502a6231c3f08927147a0a1c46d8851102905264f280fd102505065a580bf12cd04763ac807f00a62a944f18b310f9612e43aa8a4d0f6a204c63d83b501fb11c44ea40e19572232c0568ab906660f9465f8613083a1d545848ca30afa193c4bf407f815a2ad403f8031157a0b4c10880970a4a326a03fcabd01fa2ad41f680e109722ae4583875900fe02b40fd80970a4a047463240fd8eb22ad405680fd0eb2038425c8ab900fe2ad404e8149157a19e41498a0281fb2af404b8525076503866628abd0afa2ad4245875506660f9404e8153119232fc4bf864f083901fe55a8abd12121a640568c6500fe12ac07080ad00fe12ac63286990eaa177c2e486df0ac1038655c84b914d61f2c3aa85df0282172428486df105625fc25f40ad815a014c55880ad13fa2ae45588abd01c2159426a85490a960bcc46582d881c302b455880fd048a04ec25c87cb14d60bcc1df867500760f4c070824f105a20bc47d8813105215fa122c0fd156205042ef875509721f2c53583f1015a1a6412285df0eaa293434c807d07ca0ccc3098cbf12d109160708a31105e29843da830111f620ac512861b050e2dbc34840fd95720efc2ef875515720f94199809d015a293455882f30c2632fc20e88c7035e03f455887550bbe201c3a640fd99460b6c41b8b1712a102b65588ab5015a03f43bc84b9157a315c12240fd90b22af2056cab515622af425c890904ae2ac42b38abd015a12e455a828f1212) (ReplayFast.packedGroup 6 0xc8c6108d3f08361b5471c8ecf193a0a6c14c8e4f1a3e286426a8d611756349c1608e7911d2120c167821f1529000e00182ff11d22bd414d829914321d42001cab707922ae455e8333156a13dc558844d0dde087c4e18369071e069c36785d9072e000c0db46db939e288a0c6cab509ee14740418bb0809b2ad455e86fb15622abc55c875703122aec0c686db07a604d419982d109ee2cbc302804d156d1bee55c8abd15762ac41e98135165e0fba375cab5138e0ee45e746e18312181236fcab515460e0456946dd956a13dc3ab841d141a0f344e784a5174e1a9a36dcabb07a61fe409a46d98a5e1dec0ac46d38d66119232eca7103cd12766fe84650cba1272364cab509ee09d431c8398846b1d942ef852d046a1aec13e8ad117de0f3469746c79dba3b7c49989cb0b091aa605b8b22817712cc05d46a78fe21be2268c05b069207e2256c4ad09a11a46250886c80633b7476f8933006101860308424809f02bc02743739bfa0dca346c1890c09196e48b872a8ca313c450843019c9e0c02327cb7f164d19060ae8a888c6f185c3ab852f18ed18d63e685d08c3730fc69b460b9896317c4ff860a89a3168413f84d08bdb03f469f44d38eca177c36743d18d321bfc2f6896082cb2ad424d83d0827b059409e84d28c3302e405b84ae8817298c20543318116024c19844e59562140c38084e48c1310b422188c28c0729ac2fa87770dd917ce4f187cb176e17ac0c58d0d16150f463a786ee87830f741e086e283c32b1c1e881e085db10b4222842283b707cc0ed8ac683c30bb40f08600885310b421445db8a6614bc48245d795661ddc38c444189d611022e7cc4f04d51716727825c86030d141808c8e8b7b0f9c5db459d831611ba2cdc453143d166655985f911d516566258c5f0ac61a322c7c52f0eb630021b1c36305d60b8a2c5c327161d0b9618382e48b0f2ac40f38a810bde0cea2c1c09f04990b9617282e28af71404239456785360a642e6456582aa055c4da44818d1612020c1c0b30305135667284d48a73312c29c42a59896317c15245639896250a2b0cbdb03f102265598abd07de022414d8299143115761e98d028a73317c4ff8bd08a3317ac0fd45099bfa30bc5af8d2718ce2c9c00f8a0889d3016c48488d489b3241c00444d599a61acc40d44c79dbe12544b88a8c88af1a84721433183f2161428085330662115a261c9e312d912fe5f281e6866f055419b44bd83d60752255c4b90bee24b2253c52f0ef614042cf859c854b27fc15242879d860a1a24fc0df0af1008e35d823500462b4224ecde90549123613d879f0a2a3b3a240c291125503b625c8531120603b2180c301046911d64b6855c81db03b45dc44719512275c0ae8c1d0d1511ae2fa89e309721e0c21b4425849633e220dcb1d142d0dce648837283db07b45c942c79cc6399416388ab0d6607b42eb4215885e08520bdc17b056d10562c78c5e80f7210c03d432f88660cba17bc30505ed103e0138abb082a2f1c20744159566061c4fd440f804e2acc55d814d0afa2ae2202c4f5098d100e1b788e6818f031c47c863487e71f144dc43f19372291a1f6c14d0af90e76219835f14d90e6e44d846a86f31bfc5254285850a274a1b9c28517850d360698d32863f089c164431b9bd2207a032cecf1572323c5cd879f048a0b2411385e31dca3b9c76e8edf12663b4c1ce8ec100ca0a42180cd2d0d1501de45886b300ed05ee0bd8aa68567089c15942db844e0b22161c5b316bd033e72b8d2b18310186067817b00c10b063c7891305961902013c027156e2db455e42bb8f3e09ec1c98ecc84ef3b0413b42939bd22882148ce6d06350a36246879c850f123476b427b94a21e7213bca511dad09ae72e8e7284bb396c3c942579cb639ca126c9ef0ed5002e005876a848b3c5c3d142299e2e12f2113cf17090108662c5858283f7062c16141cb8bb6079a0d7c98b156905ce0488afe82df022c0d74153879228a201cc039156102266018ab2801b02ac0064087810e0222060c087018105464658aba82931b4c5574141851a1e9a09dc6c7156504d613d8aba82630c7c55d412d81fa182208ec08f100d046630b880281fb0adc30140f78522257a070c6b30fb102f64848596815b265c4cc84d280f31d5c351875080ef1e6426c4027804e2aea030c22704ed015e247879080630e6c4e589e709d1009e03080bd0062014c0134031864e2af2013cabd00c2293405e818b067e0d041998ab90972009c09d8ce7143600c405e818b06662ae40308027097224244178ce702761f2c52682f300760f4c2ea824f105a20ac40788c10bbe20a443d872c80631f2c48482f300760f4c23a824f105a20dc40784b701c1009e05e833315721f2c25c833f068220ec484806107fa29340c587550bbe0bcc01385df0eaa02f41998ab90f9612e4018890900c20ff4526818b105e1ed42a4861b00ae00c403083fd017a0ccc55c87b50c36152441782f30bbe1d5425c833f068220ec4848a4d031602b41ea89cf13a201dc30d85490f961a8c5a58c811732129c098822900f228b203bc11901ee0a6c0c680770dd614345a7812d0b2103de1998ab90f960cfc0c58525197607f4019882d03ce093c40785cf01c1015e2de88c700ae04c408c86a31901009e23a8cef163e20dc598840f082a1edc01984b701ee))))) (q (q (q (ReplayFast.packedGroup 6 0xf46247825c875f32ac3c7439d8f1a1e3a1c8c78d0f2103f607e8676871f308433b43798c8e2f121b9c6471c890dbe36c8ab286d317cc55c43658d32180a197c32f157909661ce8abc82e705cc55a40178022005c12c43378ca22aba190ca6b07a10c6e2c58abc8603165429c42cf87c616f2142c337157505761bc8aae820f005c083400d802a0032033c319052501966178067052500be30988ed11ca2b2423189cf0839000e0178ab1157a000c55c8abb066622ec1208ab303121b62021cabb156e2a7c0108b54805f2af40018abb18ca2ae41998eed1d9e312c125836919ca109458c824d0d660b3c5598d630086090469a84b5185e0c6455786950eca08cc0328157005e13345768461154231c46fe829319a62adc75d8419064612942518c211bd22974196868709760dcc0ae81891382347c71d84d50636349c7218b8f0b8a173c17c879b048a0b2411385e31dca2e6c1808e4f1cad0576559824114b612240e7845303ea29d421b85ef0bd20572032c00306d20b3c5598aaf157a319452d8a7500ca0f9c14282a9000222b40f385aa850b2aec55c806507c62af40018c65059e2acc1f38369155e29d47768d630666090411989410086339462584251a3e34a4343824b163212d4617824d06320a4c1b98dfd19220dbc55c8abd066612241b28d1f07c637f472782330eca090469a8c4b02860ebc30b815519a62e24505832306360a142e2832086df073c0fa836f13da2ae21b7c36f0c222e644568a7109710dbe625842504962c6425a8c2f049a0c641498d1f1a521a1c1b98dfd19221a5469a84d5171e37cc68b82850b8a3394669832314ea393c52d8a4f12c60c84100815d94c62e640ae406595722af40018abb059e2acc1b48aaf0d2a312c212824b16320ccc12084b5049a358c61783191a6a1acc67283b30286334c1918d1f184213543438b8f0f0a37cc60a8bc303061a545c78df315722af455d83330766055468f87650466185c0a1852d1c9e090469a8eed1bfa345c14285c5064206243718b3507aa2adc75d8ad1194a194435d89151bd238ec4f98913181e390c3a180648643347c55e835f0eca1a5455c839d156e3aec03b8ca51bd213c471d89f31c86173c19042cf957a2aec0018c6514b60da455c83330c261ddc3ad839107ce0f8c55786af059e055c1da8923094a297425d866d0bde29d41b6cb990cb90b3e1b48003157a2aec632838f15720e441f18aaf06661abc120875b0a7a184c62a8a8314fa1a64119877707ce293c6098a5b14ea23ec1678abd00062aec6328ab906d20e4455786af11f61d6c29e861318aa2a0c53e833304821a64119877707ce293c60981c902aa12241ce894106be0dd455b84e5055e01dc3d381f90b8e08dc50c87bf06de14ac40b850d11a2222a167c2cf08a629644a082a90322000414a8aad0b0e109c1da8c71156e22cc1b7836d124610742b4855f0e1a118a167ca5b11b60b3a1c8c003157a2aec632861315720ccc1d9839102ae327c5574391957a2aec0018c6515720ccc1d98369071e304c3ad853d0c262abc35782330d32315412081c902aa14b453e8a8309120d7c1ce8453083e2adc27288fb087a07e42e387bf06de060c46d845e871f2af455d8ab906662abc57686ae86d32af40018abb18ca2ae419983e5155e0ecc0a68617193d0c8672b8064859f235c0aec8fb11ee2ac44c881f90f8a30342724077855e29ca032cecf05f21e6c03282450d160b2411385e31dca2e6c1a28e631cca057403b40318d662e4401842c38ff227320dbc82f16d1047e55a8a4d1799016655a88e9105e14f40668bce8007000c71c8ab5036e0164557869505862adc75e8e4f0d26358c625824b084a2c6468f8513185e019c55c87470526123c3c78dfd072634a45598ce51dda2aec55e8ecf023e2acc55d833315d9047e66986b3064631145208d2712260be43cd82450592089c2f18ee51736047c1a242c3994a2ad202cc1b700062ad4557869905860b3c55b8c130c262aec1e48ab90e8e312c12584251632347c2898d29157a0ccc776813502aa055c0e483a11c9e2f9c1608058859f2abc3ab8ab509ee1812161c003155e1a6430986f285832aec1e489eb09d106de55c8abd15760ccc0018ab5194a1f3c55b41498ac22ad2090cab5149a20e45ae4059956a052455786991bfa2af455c8ca5156e0c843b2882f1cf20a74625824b1a3e160c27b8e391d9e29b41dc843d0b661a7c18c8293122a123c6f48058823f395c72186a1171e135469a81870111016655a86931c722adc75e839306420b041dc82c318cd013606888a08007000c5598abb157a2ae455881870111000e5578abd00062ad43ab84f7009a31ec3708ab6809b2ad427b87571562000c55c8121157a0e442268abb066628fc1c4857d18f632ec55b80590bbe327436740038c262af455883bb157638e4625842519ca106c5e0804d0d66334c19186d506320a4c247861315722af41998ab51dda2abc3ab8693156211341dc838900062ae455e8abb06662ac42268ab5155e0e2402684f70eae18145588ab507722b342ef8ccd09ee1d5c0c688f1036e2ad41dc86130246047c2f381fd16961eb4204889f072e254413a86db053d06de56181a680072adc75e8a9f166a000c1e48ab907262af41998ab1089a2ad41c48d37189610943598ce519a6) (q (ReplayFast.packedGroup 6 0x2f1c55a84f71576041455b8abd030e0c9c54f815702aa0e84577873d021202f46b18501014205444df4109956a2aec0828ab7157a0c9c0018aaf05662a7c0aa8bc7030e055c2f38ecd0d2637a4625824b1a3e027c4ff8c5f00c2144c2c1877f187e34dc4548ce506020afc5108e391bfa334c11e8d2700ae3af4727891305f224d42b1801d0a121d0c3458345052209dc084415197be1242084c2bb048a14e41644105955e0acc3b28ab50972242400189e30f96203c27b8a4d0bbe16bc0828d63014214bc666877b094e184c08485bf02a21a7c2484105956a1a4c68f8c4b13fe317c0308c3f1a6e22a4125809f0a26339418082bf1c72000c6f48aaf178e0acc669823d1a4e393c48985830efe288402b84f7149a1d9430282870972000c4f189090c4a2ad44748531020a12442ca847503ea1cc2143ce79153a0d1c28a853b0a1211a4345828d064a08a60018515050e08a41648427044d0ace55d81430da62aec55a84b91212000c4f187cb101e2abc5e384f7157a29340c386cf06620acc73c88e9105e14c44cf83990a322bb2159caaf156a1a4c0018de91896092c68f809f13fe317c03085130b061dfc61f8d371152339418082bf144238e472787ef178e14546fe85631ac62eac2568935003a27b415946d3956e0f2c55e46cf956a2abc5268abb07a612e4484800313c61f2c40784f70eae0284297877b094e116c3288aed13da1f94084818b03f205e456646039bfa32441ce45d1956a13dc2a5853517ae047a2cac00305b617621aec5d106b914ee6258c5f191107b6474853a803b115c60c801d003607b2284cde90c05127669b8ab1191212742ca44ad985e1422234ce3908ae395c25642b39d9a09ae72b826b153a0d1c544828d16520aca0edc1ff18e501ce55b89a118e203943ea846e80db039456e406b80d601cc03684690142076a363c9130ad118d655d8ab707920c9c55786af17e6000c5de81890bea1d9455a88e909ee013431a8cc3153d18d655784f715762adc1e480030bea084c1ae8af9041e1c0431a464f95da2fcc505462398de15a2284cd270c9e14222e3caaf0eca2ad409088e909ee338223ccab511d2000c298847917e60b6a2bcc4a30af103ee27b88e90006278c3b280ed0a6210842de85d907f2188c16d4071956a23a4291837101f601c44568a0a8b3b14c42de876511d21f7400185c70b3a2baa166c2cb153a0b322b7c5a1094630042b782f51641002e005817b82f62c72247c48f16390b365cd827b05991b16559818708d210a40f045798b4215e2356c88f1481161e48985cf0d26161a350c0850f5112b671c84ac8d3f20dc5ef400991fa0022339c08b19e10b1629e84eb108e0b12026c9bd009a19ca155cab511360aaa348c003051231243564687937a25d233bc0cd05ea2bd224fc0030f96111c4848b708187030c40780d3093d19b655a8a4d1a61197648480f0880f101c33046518962033417a8bd712162c0c407824f01be1fca0e7cab5149a2edc1cc40ab9566064405581ce8c8f23ec5e5453b8a761a421cecdfd073a37a449a45ab9bfa306c2d5464194be0faa317c2eb1529183669b86d30b55180e359849c8be70f442b886b311c115ee2cf857a8bc7191464545d98a621fda1c8c693072115f62be8ab48b8f23a4298863310d910fe47d8ab1105e081c21f8397089e00e22bec399072e1d0229bc7cb120e299c44544ed8eca17643178ac503f101c6474853700e213b2256c4ad012211c22adc0110551115e6fe84568aaf23a417a8556895b38e455a8a89194211c66fe847089231f045f8447986e22f2216dc5f716720a2209ecab509ee000c1cb83990e1610f416d8b2502790b6e27b855903f215d436284f285ab2934248838882a3000c44a81f913263012001c15100062aec2be8ab115721e040c4836e82a32aec0018ab9157a0ccc2be8ab10481046e00e801b17c5000e0018ab902a22adc3a3890915760f24557811b156614bc55a8abd066615f4558844d0ef612e43e784ad0c2627ac0c480f107120ee45fd42b3884e08a415942cd884e08a416d41518006242455c8abd15760ccc2be8ab1156a271c08d8ab30a5e1dec30984a7142a0eec1c183b902a20a6c14c8acd193603c458a841082372aec55e857d15720ccc558818707060a6c14c8a190b8e2aec55e857d15720ccc558818707060a6c14c8a1908c2000c48484b9156a1a4c727844d0e7e10f414e8e391896092c4ff8c5f00c22c6450b824d1d9e2b3457688a5153e31c46698ce5155e3aec35987650bbe0b3408d84f70daa1064693806709460f4448982d50a66156c23c81090dd50b563b285df0832128c21e86c70b0a15a416a84790211171e54f8ab68b8b07d43bd887e8663024419845bd8eca30022d9cce508c916ae6f483788b2b37a41b9458b9cf2314459445879c7630622bec003187d10464a8841103f115a654e83470ac31e6c12284e905910c7e2138229063d14e6113892b090514ae727825c866f2abc2788337031201da26dc57709b60bd417040e18496018458c824d01fa1dfc6178a2107a203842b844e9973612d62138226895b2acc30986f2835306a4320892a802b128c2564011802200545d0417b849605ec212448f8ebe347449b44839dce3362114cee50451109e7728cd8848b3bb412243e59dda183212ec78d04b9) (ReplayFast.packedGroup 6 0x144c55780350d6633946698323111e2c140338e3900e220bc0598e4f0fde13dc3b28bdf0006278c3e589090d0e39e45bc8515149a32942ef866d0b6a34dc2d78a5509aa314c69389130ad23aec09489450189012655b8ebd064e2cd45a0831b153e2bbc44681550092020c36f40498a1a3b3455a86931c72000c6b181d50d1e349c48985691dba3b7c1cf8495075204940248503035904ae5588d350d2a17d46528cd509aa2adc75e81fb092a314c59a8a9f1a4e055c48985691d9a32c41bd855a8113000c4f187cb15762abc3b28ab5027a000c4f187cb15762abc01a876500e22ad427b8187011201c40598abb006a2ad447888ef17be0a6c14c8a190cd204ac3098aaf0eca2ad427b8003149a2b342ef8605199a16bc39287371952136438884630db904ae08f8ab6811303ec0a88ab711f60f24193868717e62a7c0ab815507422d045778b8106e2153436487d3073232a427685eb0e4a16bc044812a82a32aec038818703e2000c4f187cb01662abc01a8765156a13dc07d8ab707920c9c59a8bf3153e055c0aa83a105b20b5c5a08aef12122b4c188817311161b243438ca90a1a13b456586e9034616bc2f5812a827b2ac45358ca5156e0f241938bf300b624244458af302ba1b94144411f864e2a7a07dc07103e202cc5578765156a13dc55d8a4d159a177c302851d0a9a25440c687310c7a282c044893d039d00d655d814300e22abc55a84f701662b0457689ed0f762adc0c5833f068229345db8035005a0ac4154855117d20164332403595761eec0c58bb7156a2abc52680710166050c27b88971562061c5be855117c2016401a8831106e0e0429a8bdf171a127a01ac0030f962ad45268abb07a613dc07d82ff17be2f5c552890b006a1a9c503824e81f7000c3e58ab5149a13dc08f8bcf0a6a1942038c071157902f655a855901f501c655d8071029a2ad45578003178e02f430c892f093102f655d807100062abc5e388530bb62ad427b890913c615ec09e8831106e20d41f78b6d156e29340f784b90006278c4848ab5063a054405e41ef8eca15e445680ed12a207e45f287d5176d04f655d807100062abc5e388530bb624242bd89e30f9630fc0f78ab509ee2db455b8a4d159a1d942ef85790b5e1ef40fc83a50bd607ec58d8c2310d503b62ef8a4d1576000c3d8834302a61eca05ecb6d156e2aec0a684c90972000c4f18853063a19d44b78bb7168d01c655e8abb00e22adc1e48003155e2ad427b8bbd064e02f4474882f0a622fcc16d87650af204f205ecabb00e22adc1938003017a2ef45578bc707923af467285631896092c68f809f13fe317c0308513156a1a4c27b8e390b0639e45758747167a14445f98cd31d9a055c0aa82db0eca1acc09683a11bd20c4c5828aef0efe28842b8805704d6108407684a509462de42da8e4f043a244c128856904fa0e9a135cabb07920bfc5ef8b9f04262a4207dc7f301f503b65748398810b27fc6258c5f0626178c30d846680e32af455a8693155e37a4625824b1a3e027c4ff8c5f00c2144c2c1877f01da329467285630d661b545108e3919a60c4c2b8805709ee1d9452685df0b5e34dc55d80bd00060214417812106fe01c42e3801f135e358c23382a50bc61d0c5d98345068e0a1c480807d1081021655d8ab50d262abc6f48c4b0496347c04f89ff18be018428985830efe03b46528ce50ac61acc36a8a211c72334c189857100ae34dc3b284f700062f1c34686050a2a02f473c81091d9a02145a98c891c9e178c4898e57153a2a241a3858b0451021655d8003155e2f1c05e80ed0eca2ad427b868d02123b3473c86931bd2312c1258d1f013e27fc62f80610a26160c3bf8ca519ca158c35986d5144238e466983130ae2015c69b8a4d0a2a393c13582910bc6226c566866d08ca20dc04242919576000c5578bc7017a03b43b28ab509ee1a340848ecd1cf21a4c6f48c4b0496347c04f89ff18be018428985830efe329467285630d661b545108e3919a60c4c2b880571a6e1454489826b0ad2178c75d846707920c9c3278a54850f000c28a8ecd0f3609141648227084e2e6c75d8bbd128a2eda114c28d063d042619983ef07c6159a076cabd156a2abc52688770b3a02f455d8aeb15aa050c18e80ec820b227c35340fb872e1a9a076cabb04de09cc16b897d154902160428bde817b000c5578bc719ca312c1258d1f013e27fc62f80610a262ad434984f71c72160c55d8c3f12121f2c4f184b91bd234dc407877f060222a415f8a21020a02f400181051bd237f468f8c4b13fe317c0308c3f1a6e22a4125809f0a26339418082bf0b061dfc5108aaf178e2ad434984f71c7203b455a8aaf149a000c28a8abb020a37a4625824b1a3e027c4ff8c5f00c2144c2c1877f187e34dc4548ce506020afc5108bc70d2613dc71c89ed15da3b340c58abd064e3aec3b2860502da2d4c07d84ad1cf2015c2b48e4f122503b666987650d66181411e8b531a4e24d4284849d00ae1d0c5d98345068e000c28a8625156a1a4c71c88db1cf22a241468229064a393c34540bd956e3af41e480bd1576050c1e58abc817b334c3b2823d1a4e015c55e832717e62a7c16d815702aa393c48980bd11d220bc0768b82817b2af40c38abb000639e453c83a11d9a1cf42b78569017a140424a4105800612e44f18909155e))) (q (q (ReplayFast.packedGroup 6 0x27c0278cd3056e144c057814d0c2e286467281ff0d66278c5db889714160c8c6f4888f0daa1aec69b80c500ce015c06180e71ac60c5c64084b881cf37f434789350039030e0018ab70a2a3aec2e780c281c3061c55d8c7f0a7e10b452240c5915237f45c88b0516be349c6338a9718a502ce51086b30da902be02780830a6200d45578abb04661d94044833306820cfc0c5818700062adc4f18bb7015e07c42cc8317199a02cc5cc862481870be43cd8e4f048a02de72b82c9068a13a2059c18b11f6000c3e58aaf09d602dc35280c5044502be00189e3030e23ec3e58ab7006a15ec25c80af102616143de85c3131e10f452240af91f6000c3e580c911822ffa027caaf156e020c0c3808903162aec199814307a620b40578b430a620d0419f8035176e225c0738453018605d40b886070a1a013c47d80030f9612c405c8813062e16643f5404f8166013c07040c3957602241998ab7112e050c00183d3105a062c5db80830c8e2abc0c380af0a620d0419f88fb0f9600d422980f50006295c533864711f61f2c06484b1018620943f3881309d6208442781e711da0c5c2f88ac90b3204ba07ac0b303e22e2c2fc831714c602dc0f38c8117321ebc25d845f05d625f412a85250502020401c40e795760ccc0c580030c8e23ec3e58aaf0e3a17c453180b90afd03860098524817323ec00187cb0192030c2758b98816f2aec00182c50b8213f40fd40b391f6000c3e58abb0af612e40fd81f917ea17c466b81db190102be29880030ed21d5c3b681d703ea191c25c82fb1336021c28384f8815723ec00187cb155e30c439489af0afe03140fc884909e231342d74089806a2abc55d82330eca061c0018d0d010623ec3e58ab70c8e278c3c08369161617c45318787129a2e6427580e70d860a3c6264083955e000c5e380351576020c727828f056a0bac54987a90142358c625824b1a3e027c6328c5f13fe01842898c2f017202dc2928e7900062adc28a8ebb009a38ec0c380ab19a62d94096868f095e339435984551bd2178c2b880e10b9e1e0404440ab851e2aec1e9814310de1b12041caaf0006020c5e340899d9a15a2041c03515761ea40508d631896092c68f809f18ca317c4ff80610a26019461785331cf2000c55b85151d76013471d8aaf030e020c6698b65025a1a3c69387811d9a393c1e885691226173c22b82c710ce34da041c03515761ea405c80b70a4a2bb2029c7690eae1db2026cabd157600d4557800300a6055c0aa835f178e2ccc55d8053029a185c0018aaf178e2aec01a8853009a1e0455b82330a6216f441788e909ee0da44f184ab0bb201c61a18d0c80a700d40268abb11d2014c55b8531155e16f400185770f7a2934119886d03da23fc041818b108201c2041cab718e211bc43987d510ca2a62038ca2d043a18ba029cc171575013601a804d18ca2af2026cabd006a2aec35487a9051e02e42928053006a013455d87a90d5202e429282eb051e01c472782b515261a5c5578de91896092c68f809f18be27fc03085130b061dfc0508d63185e28846698b650eca39e434984f700062adc75d8515194a18145588d3706ce062459f84290706182c5f682a708623b341d7827903662e3c3228379122615a2038c03515761aa43d480b90a4a02846b1804d19a60a3c73c80531896092c68f809f18be27fc0308513185e2abc6f48dfd16be000c3e585830efe28845b28035157608cc3b2869309ee2adc75d8515149a329430285af156234dc1b3818919f60e0c30589351c9e08ac766839d01ea15a448985ab13f22ddc5c74053865e071c54f404d806a0c743d44035957a00d455a804d156232945b68ab6809b01c401a81f71576053455a8187009a014c48780ab015e1494434404d80e200d455d814d009a312c1258d1f013e020c66982b70a262abc3b28dfd157600d40a68071156a1a4c27b8e390b06000c73c86691c9e0fb45b68ecd09722adc75d8515149a03b465285df0c0a37a42d78d37194e1c9439a88a901ba2954657806716be1fbc2b4891318ce278c2538915021a049a041cabb006a0534038804d157601c401a804f155e1d940c381f7029a2ad427b8003016619a42a9852f02d2041c1d08bdf088e020c318863316da2adc64186830c09013633485c70375012600187cb019a2fdc0614035955e00d43b28abb00e22ad427b8003016601242ab830b036e013455a807101662aec024830b036e155c55780350eca13dc0c38089156e0f245de83270a2215940ab815507422bbc23c404d956229ac2fa8ca5156e0f245de8327026214445f9856502ae055402683a101f610f431a841e81f72abc3b28ab509ee2e041b886c909da29ca044c07103e202cc5578765156a13dc0018a4d159a148c2ef860501f615344a885af0e6206644f0863d141627445b08148809301c40598abb189610945578d1f006a1acc6728cd30646223c125809f0a262c143b28ab50d2613dc71c85830006019c3e589e3011220bc41b8e7917be242472786870fde04ac55a86931896092c68f8583013e10942898aaf006a1acc6728cd30646223c58280671c7201c4044882f01662aec72787ef09ee1d9441b8bdf0006278c3e589090d0e06dc18782d905ce39e45bc81f1030e0fbc0248abb156a022441b818707de3b343498c4b0496347c2c1809f084a) (ReplayFast.packedGroup 6 0x17041cd4185956a23a42968bce819707fc124850d0a8a298c615407581422aec17e81df00762bac5a18075007602941328cd680eb149403a80cb0491060e55c890d0c261dec59687550d320c8457e850b06ca030c11d86fd0e061f0c4ed8a7d10aa2b220b9cabd15761d54199861302d203ec5588699031e0724154835f076a0ecc3d3892306ea15ac11f4169957a2aec1998ab7153e055c0aa81c904b1030e3098ab90d321ddc05780c280a30144052415d8c261dec59683170f7a25446088d230715030e55c85f5018505460fc89511a29053651981e682930c0c1eb8214819717ec065413d91f62f62098c21d186904be69b8ce519a6014c635868e825b20bc249853711322194106412b8eca1f7c448410d82ae118408641299bfa24d45c8801d171e173c72b8a9d068e1e6c12282c9044e109c5948a891a1611c204dcab5149a013c669823919f22ac43598ce511c22c9c6358d4b1a9a007c62f8713013607c427b8acd0eca134c0fc87311415049e69b8d1f115104960278a4f1562061c47d8ab5105e1f2c1448397089e224c08d850d03e222f454d40158d5a005208dc4b911f6191c26b808703ce26e42838590821b07f405284bb086e17bc1b640cf9c722ad44898257019e0612083c42519ca17f407a40fb957a0ccc12040f58d662b7a074c6d103f1038655e81870f0102162098084818b2ae476685150ad1030e48d8bba813f2ac42f485050f06142c42f8940811f27e408d8378811320f43c188ff105e29ac498807b115a2cb2042c8b503a10056510801481072a7448985cf058e178a035cc190236178a029c75f19ca334c3598c6b15bd013e2078abc809b1a4c5d9403589be1502016c5eb135e19ec307400d957a00d45578abb000600341e4843304360c9c592804d005a17d459d8aeb120214445f9815702aa1d94119835f0a5a1bdc2428b55045a1394438835c805b0134557804f14ea00d40068abb064e000c2198b250c8e014c119876513c617d401687cb04360f245f98a9f0dc614b40ab815506be1bdc24b84e506ee2b741ae405395760c9c4b2404f809a00d46328c3e809b00d455d8ab1001a0c9c1e4851102ae05545aa402d806a003455d8327153e055c0aa8b54801b003455d80890666225c55b400d809e00d40c1800c802b1fbc2b886c6801b00346698d37010600d45578abb156202241998ecd067e062c0278ab7002a053430b83b11432339411a81ff1a3e312c15b88a90496027c289860b057e160c18c8de91442013471d89ff18be08f42b880570a621acc0018ab70a2a3aec01a8aaf05d6393c48982f90f3600b46b18317048a0b24113842717360d1472b80850372277c12a402d80062adc28a8d1f18960adc454824b013e144c30582bf0b060c64510804d1c7627fc62f823d0ae2015c75d891305f21e6c64485e31cae0d145cd831e802b00d45588aaf009e02240c58abb066600341198015010614c447f857b156e000c3de802d19ca22e4366843d14921d9420c84a10cd6061c1a0833f192e291418b8613121a2aac2298a6309ba1042016c04d1c762adc0068aaf1bd2347c69b8c4b19a60adc454824b013e144c30582bf156227fc62f823d0ae2160c18c8a210d662aec04483331d9a0d0419f804f0006145475d803505d60a3c1848a9105c6393c18283d1005a013c01a82eb15760a3c044833f06822a44171830515620c240c381e900a6358c0de80e10c020edc1ee8beb03e5014e0268e3b156e00346f48d1f1a6e312c66982b71152092c04f85130c160afc55889ff18be08f42b885830632288455d8089067e00d41a0804f1c9e0f44175828f15220b8c1828309002a0ccc766818b0006145475d8c890bc6173c72b82f90f36091407082c9076e089c16784270d761ff2016c43b0c2608d448982f90f3609141648227084e2e6c1a28e57010a13fc0d9853f04de0eda00ac00d010614c401a8aaf157608cc3b280890316013c046808f094611f447688e50b42128c3b28abb156e000c33f80150832285445b8573139e1e243ba8d20801b2ac40c38abb01120d0419f804f010600d4557814315aa14c403585f900a600b4292835f0102003411b8035156207c455d826f04ce09cc66b80e90b4e1fca055ca0f0f7a263c45e406b809e2ac40c38abb02860f1456a83e900d602240c58ab7059e0f9c0418531000600d447f857b0156020c55881870a62285418e85c481571ef40fc87c3131e2aec56a83e902860f14175828f063a2914171842d060a0782044cab70112225c5578ab71576013c055803504661d94044800314be0f8c03e8589099a22141428cc306be0cdc1578a8a815f26bc1a440ab8eca2aec251864f0cfe22da044c08314b6000c3e58ab7011200d455881871a1a2c2c2f88a6313c62abc55d82330eca2bac24483df1732079c3ea8b630e5e02ac51a894b0699022601a8ab10481013e55b8abb009e2ac40448333112d022605783b3009e2ac455b889707ce020c557804f156229d40018a6b11f61f2c55b803500fa0dec1b583770462191c32989a709121f9c1c680890f7902be01a8aaf157608cc3b28083009e2ac453a800314d61f2c55b86170286055c0aa8a0b06be191c4f188970bea0cdc64c408983121392027caaf15761d9404483331d9a0cfc0c580030f96020c55b804d1c76312c1258d1f0b06)) (q (ReplayFast.packedGroup 6 0xc5c3e5804f13c6184c0c3877b12120b6c60f8b2d01a20e5c0b3829d185903862f5865a81ab013c02f89e3003e184c5588abd030e02a4067877b12120b6c60f8b2d02ce02dc14e8ab7125a177c52687cb072e114c4c48385096e076c20040399562301c55b85df009e0c5c0c3828f011e03844f187550c2602a43d489bb1216033c07b87cb05ca0c3c58680d306d2298c071818b067e0d04292857f14321b04052803308a6077425d80d5007214fc407828114a5038e68687870afe24943ea80e319f903464f18b0d14c61dec25c8c1f0c4a1524640880f185a139c0b58752819f184c3c585490fd21f9c46d8804818b184c3bd832a80bf2ae44f68ab1157a2ae455d818702122af455c8abb1562061c1f782990536286402f8ab5066620dc727844d05aa013c669801f0eaa184c767809b18c60ecc09a846118e22adc75d892304ea10740688de9018a07c42a98ab1089a061c16a86130ef624243908123031a069c4a8870f0809031655a83970bbe1a4c6fe8e3919ca08e43598aa708361d5462f890918d61b540598b5f0fde031473c80cf09721dec0f740cf922a27cc31140c589721dec55a86130de21e2c4a887b1173902de55d809b02ae05541d1405f95622aec55c80e080631be44ac86a6803f393c6b18ab1157602a40a58cd30472013c67286b3154e04dc20d8c2f157a017c3348c5f025e1e1405b8e39156a1a4c3f78d371a3e31ac5c8843b03ea061c01881091d9a2ae46f4809b0ae22adc75d89130a2a293406282f91cf21e6c47f882f048a0b24113842717360d1472b85e3171e14c4566801f097228542c240b795622aec0548abd00be12a40c3803106120a3c4dd8305011e24741ee83c3076d023e1768abc808f2af455d8309030e02a418d8327008e10bc03582f7158d01ae1e08aba80bf2af455d815702aa0e8402786171562061c0188109157202a40a5823102ce2adc0478d63009e33945588abb0152052c66982390d662a9c20d8c2f1bd200c455e815702aa0e8450e8c5f025e2fb40c38109046231ac17982e3060a04dc51081670c2e0c244308d370456085c11681bd031614944c0850d1a3e2e445c78ab9156e14542ef8ebb0d2e0bcc6f48e4f1d9a013c4f1826309720da40c08a5304aa04b401e821d1c7606b42f08c6707a2017c48982f900d5023e4f184b90bee2ad44178a4d0bbe1d940c2406b8f3609142f180b680bf12e40c086bb146e1e24527403195762af402f809b156e358c55880a90296013c6728cd304721acc5538127026e106c61782931a3e19a462f8c6b1bfa04bc6488de9126a34dc5c8808f0062145421d81f50972130c75d8e4f00d62af40c380a901c20a3c4648ab91692046a035c25d156a38e4067869300d6039c17c8e791cae2a745448229157a2aec2c582771d9a3aec1998a9e80632aec55e809b1d7637a46fe8ab11a6e2ae407d8ab51c721a4c1c880e71c9e244c72b82f9068a00c204dc11f157501ae4f1811a806337a455d8ab91d9e04d41e48ab71d762e6c24682450592089c21384830062120202fcabd1576055c0aa80a90746358c5588abb0152052c6698239009e33943598aa7026e106c6178293029e2ad43498e391c9e1fbc55e815702aa0e84484818714f23b3455c8b490c2e21840938d371bd20bcc25682e3122605240a78ab5105e358c5588abb0152052c6698239009e33943598aa7026e106c61782930d2638e43f78157157a061c0aa8a7915721f2c76683a11692185c6fe81270a2a177c04d80d3126a08ec558804f157a061c054886102961acc6698d63183201ac11b89f1061e10fc0f182830b5a111402f8abe8477395c1a283470f3609141648227084e2e6c75d8b4d1682324c2274149956e3af45a6831b02920f2417c84450896165c0928d1f04763b741cf834b05e108ee3cd82450592089c2138b9b068a395c0738c6b0829053e55d8d63156202a40a5804f19ca334c11c86b3154e049c11d804f01522ac455e81870c2e055c0aa83a11692301c55b85df119229e455c87cb01a626ec4858b27025e295462f8625097203dc469814f089e2afa11dcabd030e185c0ab815507422d246038ab70bbe232453c8ab90f96034c1b489bb121637a411d8e3b105e0e5c200844f0a1a092455f423b95762ac455e8187180e2adc0ab815514f2013c1b480a90296185c1d08b490bbe2ae43e580d30d76393c6b18ce519a608e43598aa7083630bc09b82930c06145475d8ecd024e12b411e8dfd126a2ac455e8187180e2adc0ab815514f2013c1b480a902961acc6698d631a6e339460c806b122a09440ab8abd030e055453c8ab90742317c312850101ee234c11d878684a331ac68f8b90847b244c72b82f9068a1582069c67f096220fc4098d0f01a508ee2298abe846f34dc6728c5f18d6347c5c84231957605540ab82f30152061c193830902922cf41d0886107ba0b8c023847a845b2aec371842907ba24743008ac684570ec4214853e842b2aec1e183db0dc508363b38cb883ef26a45c388ac83e70fec42841ef8ec2254c2d741e18a920e1a0edc95117f213840fa85c083af087461b41c791fe12e44f187cb173220620decb7f172e147c5e941bb83a20d3c4e4856b083106e64a8856b0eca28320d9c8a30e3d06b64e786810c75068e20188b281a7034c31f419987ce016a0c6c18703e2) (ReplayFast.packedGroup 6 0x55459683a1008e0b5c430890b06ca1f0c355405f956e007c0278783157a00e455d80a90c2e055c0aa8359165a0e8402f878314d60bbc62c82dd00f626e405d840a80bf2ad404483a28073007c02f85e90dfe2aec0038ab907c60a1455e8333110a0e8401c848680bf2aec0038ab907c60a1402f8abd110a19e202fc00715721d1c55c800700ea2adc00f87831576001c55c83e3050a02a430b814302ae177c55e890106660f5402f8a4d157a0e8428582f307460b744178cc9072e1d144498cfb0bca03a202fcab9156e017c55a4075899a2af202fc00715760f8c1428157157a0e844808617003e190421e812a80732af40c38a78800f00e40038abb081a2bb201cc01f156e225c4f68006806b177c3aa816e800f013c00f846b006a001c55e8abb15720ccc01c8ab50eaa013c309801f157602a40b38d13016e0a7414d829912162adc50c8b170bbe29342308c7102de220c2684039806a2af405487a8806b007c027800718261d543098777157a2aec55c833300722aec55e828f15720ccc47d8007009e184c00f877702d2090404f8035026a017c157817314ea043202fc613157604ac00f4039956a298408e810d007220bc08e8c130c262aec47d87770d320ccc0aa81c914f20e845f38921027a0b044a884b1156e0e5420e4039953e118455b805b0bbe29340b781f8806b2aec054828f13760c3c172816904660ccc10a87550c26007c34c81c9038606fc3048a6d055e01dc21885c90ad62b1c077870504062832003cabd003e02a40038ab5006a02dc6528ab6806b001c55a8abb157a2ae4199801f006a185c54f8ca5156d00d655d801f156a047455e833300be2aec55e8333003e2ad408e815702aa0e8403a80a915760bcc1718333042a20bc00f804f03121a6c67d873d0886112401a8307123a07540fa81eb12c6334401c813c80eb01d421e8a4d0e760fac55b801106ea2cf203acabb156a0ccc00f807509ee299202fca9f18e22adc526807f0312017c03a407f803e02a40e8834f03ca2d644a8407595762ad4417801f009e1b440fc895100b60f9c4f489dd162a2cf455b85df0486231c31d87670ad6126c11787630ddd00e60cc86e2806b31743e28bfc800f2af405487a900ea18440038abd051e2aec55c8333003e02a41d98215026a11841f083cf00fe0b9401a843d0e76110c01c87c6806b2aec0548abd051e007c03a861115720ccc003846100fe0ecc1f080d718e2085411980350376063c0c880a9051e0b944dd84b901b2036c0fb80a503a6150c0e2891d085a221a03fc86718ba12e446e8a7080eb013c55d801f157a2ae41998241051e242404f800701520ecc10a813505ca0f8403a843d0e76110c01c8cd080eb007c55d8abd1572001c14780d7025604d201cc91d03d6074a01acabb003e2ae455e8333051e034c30a80750a15001e55e8ab90c2e034c003801f06920254048808d0c2e0a3c06b80351292104201ac0950122007c0dc8a64800f185c0698ab91576055c054815506c6013c00f8abd0666090414789090c2e027c2858007087a06ac1f58505007216a410881410bde20bc42388d3057a1f341f88034800f013c30b801f0f0612e43f68abb157a0ccc120828f1212027c0ab80a902aa0d8c18782e5042a01fc46988c111ba236c01c8ae508a626945348a59092e2f74218842d156e0504563820d0f9a001c5648195098901fe0278abb003e2af419989090c2e12e43c1807f11b22b9406a87e307ce1b8c59e801f157604ac55b407f809e185c00f878309721fb455d8abd066609041478909013e055c01c845314d2296424b8bdd02821f3403f8801098a05f40f986e281af2aec1998ab708662cf41e4821b177d035638080f9045d034e0278abb003e2af455c833304820a3c484809f03121bdc38b843108920a3c55d8609066602a410a82e50f8e247425e409f851e164c43387830972142c04f854711ba236403a80d301aa25440fc829f01be17bc1f9845e81ab24840d5895c81a71efc4e2807e80eb303467d85a880bf007c0548919010900e60ab80a902aa0d8c5fe80d70f9a050450c8cc30491007e02f801f009e00e455e80d310ee2aec558818703be02a40a181d903ea2cdc1798b4315da00ec1e9818b00ea339c55b8ab5149a184c5168b2d049e06bc12f81b680eb01d462c40d3809e007c02f89e315762af45588039166e033c05487a901aa2ad201cc039156a2aec027801f0c26017c5588abd030e02a40708bbd064e2a7c05b882f02ae05541d08b4101a5038601c8ab515622af455d801f00be061c03940d38ef62cb416d8d1880e70bcc054804f01a217fc03940d1956e1d54309809101a101ce1fe86130ef62cb455b8a4d0bbe0e5c069829d05360a644988401143214040fc834302da262403940d385b220bc605893103f2114c1a1873c807300e400f8abd1562061c55d80a9051e26ec62c82ef18c232b4138826d04de143405282490a4a05042e640718c261dec5968ab70bbe1d544178c0b01a224c403881f881a3025464282db02ba062c58a40399576007c55e805f00722ad44f187550c262ac40c380a90f9603441938a9f079202dc092882f02ae055432388fb0e4a29e41d08b4d16822bbc22780e1072e26440698b0311821f9c2e9865503ae079a068c05f157a2aec00f8039156a035455881f1156e)))) (q (q (q (ReplayFast.packedGroup 6 0x248c54e8ceb068e0a9c3cd8d1f1c72091407382c90b1612d2039c2f3000e2acc2a582d880e32af455c801705e6001c5598333089a0b6464e854b0ef62aa200bc017157500a621382270591005e0038ab3004e0014014882f002e0f2455e8327156615243bd86130eaa1c6c5968cfb0dc6302c36b83e7012a26fa037c00715660ff43da87fb000e2acc1fe88ff0a92009c18b89e30f961ed45cc84b9080e0bcc543406b944230bc44b841a802f00a4002800715662adc55e8a4d105e005c01387550bbe152447f871b00de00ec1e9806b03160d0c0ae84f5020901be55986130ef62cb409f8ab7149a20bc068801480d7184c3bd8b2d196a33ec144893080732adc2ef85151d7609ec122803905923b34274405f84ee0aec12282c9044e109c2418edd160224aa028c03b0f6a001c55983170c8e0bcc0f381ff064e2b8c64d404f877622f2025cab70f6a001c5598317105e191c47d82f303ce13bc13487cb07a600ec55b8a4d13c6202c12786a7043a2c0c44083970bd6286c03e8b0a80532aec55c8007157a0ccc2268028808f2acc309813e806f2af419985a3193500a655987550a92327438d40179576005c0038ab3005200dc1ec803b19ae2adc13f8317008e1a940e34047800e2acc023877b0eaa04ea023c017006e00ec66b800715660f4c3108267076d00de0148005000e2acc0138755157a25ac0c48b3311fe01c2014cabd000e2acc3aa800515720ccc5998b0913822ada00bcabb000e2acc002801716662adc3da83170c8e053200bcabb002e2adc5994023821e044c0ad401795762ae455e8005000e2acc3aa833316122702002cabb000a2ad40038ab318c637a40138ce51ac200dc0118e7905be317c3af848f157a301c15080291c9e028c053854b0a2a14943098d1f0a2630bc51080470076005c236866719ad011e6b08ce518be123c3af8d1f0a2630bc75d8ab30ef637a466986b30eaa2aa46358c7716121ab4766804a8067319c60c852b0b9e0b32011c00715662ad417e8005006e2af411987550c262ccc55b831700460f4c513821d042200cc0c5854912d61a9447a4033800e2acc0138ab7062e184c55e8cb5189a21cc57d8c9b0c5a07fc1ff877b0a9223fc59686710966298c3ea8a7b0f9215fa011c037156a00145998ab7157a008c0198a1d000900ce0038ab30eaa25ac3528613027e0d0419f818b062e0bf446d88d710761f6c019800715661d544b586a50312184c09f8a7d121a23fc2a4831704660bf4065898108a6143421a854508e6124c28781cb032a04044a8821d038218fc4208b94806714940fe8033039608744ad82530762098437340239bd2001c5598c631ac2009c6728cd3047233e458e8d1b185e288401b8ab505fa00145998ab70a2a3aec3578d37157a08cc3aa86130d6638ec5878d1f00723b340238023143a0012011cc5f0ef625ac0978c6b165a1a9467d85711722008c72783d112260be43cd88db11ae09141648227084e2e6c1a28e570bc62e3c28b8a550faa2dca011ce63055a008a025ce3b0ae234dc55a85f305961e6c12282c9044e109c0418b9a808f001c5598755128d00e655b8c4d0eaa184c03e8c5b16121f5c57b841c806f2ae455e8333089a2ad40028335000e2acc2d18b33193a0b0c55b85df18b61d5411f856b0831001655d8e3b1bd2001c5598c631ac2009c01c8ca318be1d7c6728ab50542152c433841b185e288417e82e11216011c4f1877b0f96146c55e80a701461494309810b0d7637f45af865d0036319c02b8029189a2ccc25c880f02c62dac68f8bf5000a0e2c29087bd092a34dc73c86b30eaa177c38d887314fe0624316824f1962393c669812f006e31ac5e98128807300e446d80470c4900e655d8ab5000e00e40258ab51665012e55a8047156e012c55e800715660c5c4f186130eaa1d2411986b90f9623642a78a3d19021ebc32582d3083a18fc1e6847e8097001c5598027062e1a945cc8b670916062455e89e305fa033c119809d012e0b8c3e5890b1886203453180c9169612ec07187af0a4a256c01983b10131011e55d8ab9156a1e040c48047156a2ae43c08189000e2acc3aa896a808f001c55982a10a961dec554403995660a843098b12803f08742044015956a0e5c46283990b6e13d44fb4007802a007c01c80af156e19ec37f85f51576001c0548783178e0c842858afd157a064c34e832706122184035842b008e0a6c14c856714320a2c04288ad123a01ec1744015802a2af4025809b000e2af400a8abb02ae055433c404b9576001c00f8039009e02a455b8a1d00a219e455281550e66268406188eb178d005655e801f00722aec0038bc710a6042400a8877112e2ada00acabd000e2aec0278039178e0c24429801f015200541938d0500d610ac55a808905d2247403a851103b207a41e34015809e339462f848f0ebe1acc6698c6b071e2aec01c8bc7000e2af442981091d9a393c00f8ab71d76145400a80a9157a013c01c88531576017c1a78ab70bbe2f1c00381090612007c285878314d617d41778c59051e023c17182dd030601ec182843b095206840cf891d0e2e01bc1ee818b157e2dbc54781fd018e30343764015956a38e434980891cf237a4039804b1ac630bc68f801480eb013c00f8039178e2aec55e83271a0a2ad404488530f06001c054861702ae) (ReplayFast.packedGroup 6 0xa629585cf00e1003e43a8145001d009e0268e57153a2e6c3cf82450592089c21381a90905009655b835b02620d4a00ac2f90051003e0078b54800f2cbc1e54005957a00f40138007002a00143578024804f001c5598027002a1ddc34c8abb007a00143098755099e152c467829d051e2ad401886130eee29ac190803a80632ae41f183330e8e1e5455b8031149a00d201dcb2d15e500c655b85df149a09d4463839703f217942624015800a00540288ab7157600541e9803d000a2bec55c802500de001401e8015157600ec55a8297052a335c1338ae6804b2aec03b83d300760bcc14d82991076093c573825f1a25007e2b8801e802b001c55980270ef6005475e8ab71c9e37a46318d6119ca334c11c86b3154e106c6178a210c262aec01e80050e8e026c59a8ab91d9a0f9c59682db0d76009471c87ef006239e42c089870596317c1d3879b025e15c44898a9d1736109c1f282c9044d00c655a839715660ff441b8abb064e1d544a3896b11fe302c0c486a3126207e42298389118a132c0b181c6804b2adc19383c919be0c34015835e802b2ac400a8025051e0012012cab5149a001441b80071566009c3bd8abb064e0f242ef87550c2600f43a38b3515720f9c59682db072e00c427a80c502a230e422987b104fe132c32a82f500aa0d445028024803f24d44898c19153a395c0394015800e2acc013877b1d76393c6f48c631ac2339466982390d662a9c20d8c2f14421d543098abb007a001402d88370d2629341478e390fde007c28a80d1165a0e5c00a8317149a177c55d833300fa240462d80ad1082320c4bc80e50cc100567668015000e2acc01386130ef62cb41cb8a4d0eaa16044a388ff0012302c2498a7d126205442c68a570f620e2c23188e30b6d005662f812f0ae2244c17c879b048a0b24113842717362a7473c8015128d007e7278de9000e2acc6318d61004e339466982390d662a9c20d8c2f1442016c3498005157600f41478e390fde20dc75d85df0eaa184c55c8ecf0666240462d8275118e32341cb804518be04bc2b8891305f2007c55986130eaa248c526877b128e25ac47f8a830d4602143d887ad03f2198405a85ba803f39e41798a9d1736123412282c9044e109c19689f3140213d400f4045872e2ac455c844d0666001441b800715661d542c0894712d62a0c0c48085008a08743d881f9040a13d41ab8c4104a5016e002828f156900f655d8005000e2acc013803d053a0a3c55a805d00f6184c3aa8ab7079227ac03186990eee304c63b805b19d2233c58b85550e29018e55d80071566009c002803d00ba01ec55b83c913d6339466982390d662a9c75e8613051e2ad43498e391c9e0a7473c8d610ef6307c0858a4f125a2b5c68f80651dbe0e4c67f405d85320a6c1478abb05e600ec1e982d300ba021c028807715ce093c110883b00c6089468983f700d20fd203dc005051e0a7455d807b0792177c0038ab30eaa184c55a8a4d09ee3334018839704ea2fbc2b6895680f700141478ab5000e2acc0138613149a0a7455d877b121201ec4f187cb01a22cb460f84b7111226fc4c4816c80f7184c55d8ab9066633342538acd03f2104458a810a80a7244c029404b9566184c64f403d8096001401e8ab700a32aec1938b2f153d012e041803d00fe01ec55d80510095020e55c803d010e0012032c2a31a6e2ac46f4841b115201942568082811b34dc6f48d1f01cd01ce5448072810f157455d403d800e2acc013803d13c601ec32384b9010e101a044c4f7089a0dac4e18055043e1e9416a404791f62acc29e8b2b0fce1bd201ecab9007a001c559807b000a011c55b8abb07920ccc14d829911b62a7c1de8021038a080425c8a5b082d011e00380468107015c489807080531e6c1a28028807b2ae455d833300fe01ec0418a4d000e2acc3aa8613000a212404483cd007a23140028a4d1092087a01ec8db000e2acc3aa8613000a212460483bd0caa00f44088bef002902262ef8275118e0052042c5df149a1d5430983d50792248c13a88c7083a0e5c2db86f909ea189a041c007008d01fe147800480f700141478ab480ef2aec1a0852680eb278c55885f50eee1a6419d81a300132a0c0044073868e2ca4146801680e30b2c029ca9d00731e6c014cb9b002f09140144005800e0014559801719460bcc55882d90a96219a00bc007000a1abc558400595762af400b807100e60bcc0038ab3004e0b8416c8ca31216028c05385250ef6184c002803b07a632d4168824f0cce12e403b4005800e2acc013801705e60b6405180a70a4a184c6728ca318be123c3af877b05c20014038807318c637a46b08cd30d661d545548c6b18ee33ec470838f1a6e30bc0298a2100ea00e41378b348073001400b800715660bcc16c80a3014e14940138ca30ef601c40398aa90d2637a46318d6119ca317c247875f0d66334c635838f185e2884309875518ee23845f68e4f19f634dc02980750d2e0ebc3518189165a2bbc170890b1cf22adc75d80d10bbe0b2c498803907022a742a289130a02319c61c81f91c7209fc0b182a702a6195203bcbf501e101d66f48ce518be123c3af86b3071e30bc5f6869316123b3472786a303121dec596875515de0b844858e791bfa189430189e30972042c07889350956148448a80eb0702131c4fc80bf1226)) (q (ReplayFast.packedGroup 6 0x2f1c0218017157a2aec0078c650f5214cc18e8ab30ef6285457d83d300060c5c3de803d1c76011430b861f02ee046440e838107f22edc35886d7033a30e432b8a5714ce066c6234045807a38ec0018017157a2aec0078c650f5214cc18e8ab30ef628545e382eb051e2bec1e983bb06d2000c3de8abb03f230e43e1827f04aa0ae4153859b0845010e55b8c06807b005c55e8abb001e30f41e9803d0c2e09bc1db403d957a005c0078abb0f520c745598003039a31942998757178e27fc672856318be393c3508e79189605ec57d8ecd084a092c1dd8c77028e34dc50b81371d76041c617817f0f0a0da4017c0030ef6285424a86bb0fde0b2c3cd82450592089c2138b9b153a244c6f48570801f003c00b8abd157601dc14782eb00ba0cfc1b082d0801f003c0068ab2801f2aec55e801700062f1c0078017039a000c01786130ef618b425c838a801f0c9c007402f957a2aec1198531000623fc53e8a83178e00ec3bd8103142a00343098003062e1bcc3528b990006145c3ea850f0d9a07e435f802c802f0034559852f007a00bc0068ab3002e010c18580451566184c55a84f70eca2af43a884f30d7e024c0458091156a1dec05e829d09b501163098ab50eca2aec00183d50792248c55b84a10bbe0c5c1c08c830ba2139c0f34043807a2ad400b889f005e0034559861309ee1d9455e8abb0a5e1dec3a888450b3e1404279857b09b6069447787f30a521af435f81b1053a118c68486a6802f0034559852f007a2ad4349802f008600346b08c4b0496334c15b8b1919ca0c8c359838f185e093418c87651bd2288471c8ab30c2631dc470857100ae005c1858abd00aa24047668e790006163c24a8045007a2ad4021800d1566184c55e8abb00060b6c0688327077901160228ebd0596393c0294045956a293455e81f9072e2b343d8829d02bd005e559852f0d263584625824b19a60adc58c804319ca0c8c359838f185e093418c87651bd22884559861318ee23842b880571a6e39e455e800318be27fc2c783fd08ca12542f1804d153a0d1c02289011d9a005a02ac613156a1d9455d800307aa0f2449182750c722adc25081f9062e29341c08acc802f162c3cd8016808b1d9455d800307aa0f244918ab719960fe2021c92f001a2aca01ec03d005e2af461e890b0f5214cc632857b0c262af455d802f0f52028463289ff19a6312c12582b71632317c07e824d0d4230bc18c853316ca393c1198e790eca1a5c0018cdb156234dc2f686b30e3614b43478c07091612543c28ab71d763b3411a8de917da0ebc165879b048a0b24113842717362a744898c6713f238ec322892f0b6500f60068ab2805f1d940068ab316a229f4541802f156a216c497859f0eca2ad442d882f03da23a427b8ab3000625ac21c85a51696059415589db137d00e604980910ab231a2017cabd157608cc0068ab3150629f45a886af0c262ac401d802f001a1abc55d8abd15662ac401d8003062e08cc3098a8314fa2d4401e84cd013600e41ea89f514c6010c0318b4b00021f24466828f00ba247c1a08cfa80732aec55e83b5067e0d0402e402f91fe0eec2bd8781005e0f541e48042805f2aec3578ab11566184c55e83bb0f02000c01d88ff0af61dec081876512d61a9418b82330a5a00e455d86af15621e0455e803b0466062c0178b15008900e602a83270086273c01c8a57133a2ea201cc003007228d433d87c9097d010e559861313ea1d94642841d0a5a000c3de802f03f21b2c3d58a7b0c9a190c358403d801a2acc0018abb157a1abc558803b062e184c1198a8314fa2d4402183d507920ec420e89f50cfa298c01e806309ce06245a587d50f0234343e48a35067a247a01ecab300060c5c55e8abb0466184c4fa87650a5a1ef4208802f0d961eac0f38b4b19ed00be3b28ab30c2614b400187bd083a19f44fa892500fa1f545a58a7b09d603043268929148600f40178463032e2a12021c00d1ac2312c1258cd3056e2c6468d8c2f0d5e04dc55d8abd15662ac401d8de91442184c11a82330eca14b469b8a8314fa2d4468f80430122024c2788a5500c6062402d833f0682017202dcde91896334c15b88a9164e2fb434b87b309aa2e3c72783af15761b8c6f48bed157a24047668003007614543b286971a1a016c75d82670c51010e0218abd15761abc558803b00ca0cfc1a0805c80cb2af455d82330eca2acc309852d00061ef448086e300aa0f9c16781890d6200e40fc8159132a190c52b876f048e18fc01789cf094a06d41d68a53114609fc38f820912aa157c361406389e22acc3b28159109a088c3b78a4301fe00bc2ba405d851e1d2a02dce4f1bd2000c32289f90b0e005472b8c191c7620bc2dc405595761b8c68682cf0071010e55e8abb12021abc558803b1566184c001831704661d940c58925170a1b8c1f380450312056402a8abd008600ea02ac41913ea12943ea8a6314a613ac13f8929067200f65598613083a1a043b787650a5a000c01e841116ea06cc0da404595762af43578ab10076000c5c2892503162acc30983170466343402189f5007a1f5453184e68087000c49d80c114b61f5201ec7651566184c2968003083a27d42088a7b0f86190c395403b95762adc19383c90136086c21983550056010a01cc3ab000500d6048867280632adc75d89330071) (ReplayFast.packedGroup 6 0x43d480a11ac230bc03380031bd2016424a8ce50ac612e45e389e3051e0bac56d8e790466184c4df800f077633ac71d8343054d0076625824b157600246328c5f13fe018458c824d0002005c43388570f5202846b08c2f00ce37f40018de916be016414782eb15b615ec24a8d37178e278c6728e7919a604bc35989bf126a1194603801b0c1a303c75d852b06e6393c01982cb004e38ea00bcc4b04962aec0048c6518be27fc0308b19049a1ea40508d6100020a3c1758adb1bfa31ec55b8ebb10ce15ec69b88571bd230bc5af8067002a0024632828f05d62b6c22d850d000601643de8bc713c61f2c00b86750baa263c23b81750cb2013a00bcecd0002000c0048c651bd22f1c28a89ff0f5202846b08c5f1cf237f46258cd30d66184c5b285ed14820eec49a8369168e24540768e3b00650056245836e8013002429e800d1565002655e802b157600b455b83c9064e00040018017156a20bc47484f70eae033463d809b166a00340f08021009600241b58025002a2aec55b83270792005c55a84f7105e23a4001836b004a0ddc1be8ab1040e01041cc81a715de0624044401582c2008a004c02d156e000c00b8ab511d21ad40008647105e2aec63d800d008e0c9c0258ab1013613dc3ab80cd0c26278c7668009007a024404a8042801300046fe8017156a23a40168ab718f600346b08c4b084a3394025841b185e37a45af800b00ce38e466983231a22349c49a83910006002435a8647008e29f42d88d371d7a1a4c68f801d009a00547278e568057003455940238056008a016c02d001a2aca016c017156a20bc52681210002000c3238b4b0651005e00b853d001a2aca00bcabd001a000400189e315661d5c01681e1005e00ec0168017097100be558845918ee175c30e8a7d017228ec03a401795661d5c000800313c60c5c05c864714c6002400b88fb0f962aec4068813170e32045958b4b09d6139c53e88bf088215d4252819719ae2fd40fc866f0d0a290c63c402d95661d5c000800313c6191c00b87cb157631ec55b831714c602e425c8b8719022bc45a584e703f61964331813a802f005c29e800d1565005e00686af15622aec603801680533b3400f8c85127e2eda00fc9150d76007a00bcab3094e2adc55980030eca2aec55e82330c2614b43578ab10012278c47d87cb0f7a00b400b833300fa1e040c48bb502b229f43b7865f0c9623cc506841d14ae12941e68cbf0c92236c40b4017800600043238ab3156e0c5c53186af15622af414780290fce005a016c0030002278c32388fb0f962e1c40688db165500a600187bd15660c5c4f187cb157629ec5a581e70cbe13ac58d81fb047d005e00189e3124a1ee45ab400f9bfa2d7c69b8ebb1a3e0d9c45480e7126a349c2e7852b001e0be454e803112290006000800d1565000600680010a5e184c18a40118dba00b2007cc67183200a2000c001001a2aca000c52f00022af400b800f005e00340458093000602441b28ab1157601dc3ab84f107a600440008abd002e003c0178ab5113e2aec03b875709e20f4c0018a4d062e011402d830b067e0a645a2805305a1004655b8327166a01443098aef00ba016c109801104b600fa02ec75709e201e40224053843a00fc12d820e808b2ad4049808b0122167c05e8879070100be2978c65187a242c2bd400f80022d443ab84f10006231446688d70aea040407984008003003c55a84f7002e2af40068ab30eae000455b802f00b201145a888e901990116028852f00b900be0078017157a00345598abb00022adc1e5863715620c9c3098b350eae2ad427b805115de00bc08a8723051604445d1402f808a003c00b8abd039a00345598abb00022adc028852f1cf23584625842519ca0f2c31b841b185e092c09b8b351d7a1d5c57d8ecd00ee2ad427b8e3907a637a4510802f00b6084c0298010805f3584625842519ca106c6178d371566317c2b189ff020e393c0bf802e80a7096c01f4045801e005c55e81cd001a2acc55d8001156e0f2c31b8ab1064e32d43098757156a2d44474882f10b600f404a8043957600345598757156a13dc028831b18661c8c348403d956a20bc47484f715760f4c0b0857c8003003c00b8abd001a2acc3ab8077156a13dc0018317007a010c02c805b00020a6429a805c8087005c55e8afb15760f4c021804502ee04645db4045801e005c55e81cd001a2ad4559804310fa1774001803d149a1d5c27b8abb07a60114029818b124a0ed465a8b2f127216bc67e80b5145501160078017157a07340068d61189610946728ab51566010c3b9841b185e1a2443e80030bd600f473c800b1bd2117457d806b1d9a1a4c71c8abb0ac60ff41dd88e10ae2015c031832700a22d0402240639ac2312c2128ce515661dcc20d8c2f0ae21a4c75d82cb00622a74727891280bb2bd417f80cc80b72aec5d682b1165e02c202cc52f1a0d014e57d8abb00ee0f4c5db82cf196a0edc19f8b2f1759011665a806c8087003c00b800d1566000c18b8ab5149a13dc55d83d303f230e41cb8acd04fe19b441a883107020bd43fd85350966093c3fa8ace807b2ad45268017157a0034559875715f613dc55d83d300062d44474882f10b62e0453e8a8300b2333c066837f09f6065444e85eb007e1a1413f860f0e0e05944ed81cf127a082a007cabb0006))) (q (q (ReplayFast.packedGroup 5 0x343ab8abb0666184c63b8ab1156a13dc55b8a4d0022021c58484d280232aec0038333001e2ad4009800d0eae184c63b8ab109ee2adc37083b90006293403e816d01ba129c55a8a4d0006104465481f912a227443be8010802b001c009800f001a1d5c55d83330c2631dc558844d0002000c4f18ab509ee1f2c02c890909720b6c1dd880f0b0a0ee41c4898c800f00540038ab0802b00343ab861318ed001e000800f1c72004c0068d611d9a005c55a84f70eae37a43098c771896092c2128857003633940058c2f00ce005400189e3157600243e58019064e001c33b8aef15ea111c55182ff094218c4361838116960e646368133022d00663498003156e3aec28a8018803737f46178b5f0006278c633801b094e26fa00cce7900ae2f5400e40158972004c30980010006007c0078ab50d2637f4625842519ca05ec66983230d660e3c3ab8de9001a31dc6b0800b08ba02cc71c8c2f11c2349c02b89351d9a002473c80190026184c000800313c6007c0078ab50d2637f4625842519ca05ec66983230d660e3c3ab8de9001a31dc6b0800b08ba02cc71c8c2f11c2349c02b8ecd002e002473c851501ba393c014801480333af41658021003234ac1d3879b003900860048b350d2639e460c804d153a017c5448e4f1cad007e0078ab50d26312c009842519ca05ec66983230d660e3c3ab8de9001a184c63b8d61001611740598e39185e238469380571d9a000c0048e79156e3aec28a82cb0f36007673c82450592089c2138b9b153a393c4894017801e004c0068d61189633940058425156a1a4c71c80010496000c4338563178e34dc42b80f51bd230bc256806700ae00740bf8001000637a402c84a7092a12e43bd80091cf237f400b401d9ac2312c125842510ae30bc00080031bd20164253849509721dec62f80091cf237f409780178986393c00f40139576004c1df86130666003c55a875700062db43d98ab707aa293403e85df01ba27d4366846f1906260c5a584c109c6079a009c01318f62ada009c001112e2ac400189e3001e2ad452684b909ee2aec00487570f96007433a8af10baa01dc5db833f02ea05c400b81390d6e0e8429287a5009218ac5ef80810026242c35a80ab01e6165a00ec00f156a03b400e84a6802f000c4f18bb7002e01645a389090f7a2b340bc8450803b333400189e300aa07e461487b2802f242401a4015921213dc00480030f9600e410c829d096d003e55d800900061ea40508bc7180e003c00a8aba801f2adc7668abb0012319400b828f05d62b6c2bd8867003a0f4c55d8003178e301c625824b157600246328c5f13fe018458c824d10ae) (ReplayFast.packedGroup 2 0xdf400a800f001a1d5c199861318ee2ac42268ab509ee29342ef86e10772069c56684d31612021c2d780dd0e1d002675e8009010e172c01b40099a6e312c21280091a3e22a43498ce50016092c42b8c2f00ce015c73c82cb19a60c8c0048b350d2639e4000808d009a2a7402f8a891c9e395a008c007001e)) (q (ReplayFast.packedGroup 1 0x655e80070026003c006875715760ccc3098c771562312c125842510ae358455a8e390002000c6f4801b00222cd41bd80090006001c55d8011166a) (ReplayFast.packedGroup 0 0xaaf000a0004297800d15650006000800d1565))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40400008090000000a000a000000004000000084024000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40400008090000000a000a000000004000000084024000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40400008090000000a000a000000004000000084024000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 77, 86, 91, 122, 157, 159, 173, 175, 204, 207, 215, 234, 242] 0x40400008090000000a000a000000004000000084024000010000000000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
