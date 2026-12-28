import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe61ac31823) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c678c7)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe65c5388)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcbd9031e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x13224444809) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbcd722e2)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf4de2258)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12589a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11a804)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf21d432855) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xed5d3254)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21b43284d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123816)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1941a825)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x107607262)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21a432849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc4581300)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2102202402803004)) (.fork (leaf 0x1021fc3d877) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfbdf03de)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61d439853) (leaf 0x146685508))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e440879)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x111e1c436)) (leaf 0x1be3746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0xda1a432825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac738e3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf21d439855) (leaf 0x14785e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe95cb252)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21b43582d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122814)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x4207c0e81b)) (.fork (leaf 0x15623c45883) (leaf 0x151872))) (.fork (.fork (leaf 0x108153) (leaf 0x103e003fe)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea39462865)) (.fork (leaf 0xd219c32829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4e01c)) (.fork (leaf 0xfa1ec3983b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf8dea25a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x114a27)) (.fork (leaf 0x1021c43786d) (leaf 0x144681286))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10fe18268)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb7d68236)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea1d432835) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf0dda256)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xe21bc2782f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10a60d418)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc7d8830e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14620c11803)) (.fork (leaf 0x2022043c841) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfedf63ea)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2ec568ab)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe619431823) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xca18c22825) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be36c678cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe7dc8250)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x7a0d40e815)) (.fork (leaf 0x1922a444809) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea39471865)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5)) (.fork (leaf 0x1021e434839) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12d8aa)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de1bc2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdc5b124a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x16e2644b893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10e615266)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb5d64234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfa1d432835) (leaf 0x149862))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xeedd63aa)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xda1942682d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd55a3246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x620bc1682b)) (.fork (leaf 0x11518f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d21a432829) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc658523e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2022043f879) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12f82e)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61dc39853) (leaf 0x148689510))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c4f897)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x113e2043e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xd219422825) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xea1cc32855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeb5cf252)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1b43584d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd1d9c244)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x14227c1081f)) (.fork (leaf 0x19a2b44888d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x105e04262)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21a433849) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc2d7e23c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x6704e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xfadee25c)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145683504))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xea1cc32863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x2bb))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x110e1a432)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d639c718a3)) (.fork (leaf 0xee19c23827) (leaf 0x125643484))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb9d6c236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfe1dc39867) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12c828)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3584f) (leaf 0x142854))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd8daa248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x16626c49883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1338b6)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde1ac3182b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc9d8c240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15222414809)) (.fork (leaf 0x18622c41803) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xffdf83ee)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x128820)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17e2ec5b8b3)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea19431845) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba36c668cb)) (leaf 0x340380600a113c27048020))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14685c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe75c7250)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61ac3184b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x121892)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15226444809) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023fc60881)) (.fork (leaf 0x1021e43b859) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf5de4258)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10c159) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 80 [79, 78, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb4d62234)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xf21d42a835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee5d5254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd45a1246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xde19c17827)) (.fork (leaf 0x10d18f) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x108e0a264)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1d21e434865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11f80e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2402803004003004)) (.fork (leaf 0x1021fc3b85f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfcdf225c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61d439863) (leaf 0x1448d8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12789e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc4087f)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11361f26a)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xea1a432845) (leaf 0x138840))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfa1d439855) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea5cd252)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0xda1ac3284d) (leaf 0x140850))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1318b2)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21a433849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x5702e)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12e82c)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021c436851) (leaf 0x144e82502))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd219c32863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b7))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110619430)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce19c31827) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb8d6a236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x110a1f)) (.fork (leaf 0xf21dc39837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf1ddc256)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13625449883) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10ae0e41a)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d61b43582b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x120810)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12222408809)) (.fork (leaf 0x12622c41803) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xff5f73ec)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x115623444)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da3ac728e3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x129822)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3ac7186b)) (.fork (leaf 0xe21b435865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xced96242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13623445883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21a433865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf7de825a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x10716f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134838)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d6394718c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb6d66234)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c5b877)) (.fork (leaf 0xea1942a835) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12b8a6)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde1ac1782b)) (.fork (leaf 0x16224447889) (leaf 0x154878))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c63867)) (.fork (leaf 0x1d61b435863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc758723e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x2022043c871) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfe5f525e)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61dc39863) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe35bf24e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c4f89b)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x114621440)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x116a2b)) (.fork (leaf 0x1ca1a432825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb2d5e2ba)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ea1d439865) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12a8a4)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd259d338)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x10e18d) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x106605262)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xe21a432849) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc357f2fc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x73066)) (.fork (leaf 0x1021f43d86d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfb5ef3dc)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xee1d439853) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x13225c4a889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11161b434)) (leaf 0x10e1d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x126645274))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xbbd702de)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf3de0258)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x10e1ed)) (.fork (leaf 0x1de1bc3584f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd9dac248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2644a893) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1d61ec3786b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcad8e240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18624c41803) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe5dc4250)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3946a8c5)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11762726c)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xd219431825) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c6b8c7)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe6dc6250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239c72869)) (.fork (leaf 0x1d61ec35863) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121812)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15224444809) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc70881)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf55e3258)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10210418821) (leaf 0xdb5af24a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x1aa25449815) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ca19422825) (leaf 0x139842))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb4561234)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xf21d432835) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xeddd4254)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123896)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1328b4)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c63867)) (.fork (leaf 0xf21a432829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc4d82302)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x610a212422843084)) (.fork (leaf 0x1021fc3d86f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfc5f13e0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e638c59873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x144858))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe0dba24c)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f44087d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1358ba)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfa1d439865) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b435865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x122894)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15626c45883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x10c153) (leaf 0x131832)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca31452865)) (.fork (leaf 0x1d21a433865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x5602c)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xf95eb25a)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1161ef)) (.fork (leaf 0x1021c436869) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdd5b3364)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110619268)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb8569236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10ea1b)) (.fork (leaf 0xf21dc39867) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xf15db256)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x124898)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x720dc1a833)) (.fork (leaf 0x12e25449883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10ae0e264)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce31c53867)) (.fork (leaf 0x1d61b43584b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc8589310)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x18620c21803)) (.fork (leaf 0x20220430841) (leaf 0x14e86c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xff5f725e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61cc31853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac568ab)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ca19431825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3ac678cb)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe7dc838e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xce595242)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xba1540e815)) (.fork (leaf 0x11e23445883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1035ff260)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21a433865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x85)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf75e725a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10e615428)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb6565234)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfa1d42a835) (leaf 0x1498e2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12b826)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1da1b43284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x12223c46889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de39c638a7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043e879) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12f8ae)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c5b897)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11462126a)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ca1a432845) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb255d2b8)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xea1cc32835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a824)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd1d9c336)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7a0d416825)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x105e04406)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21a433829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc357f23c)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x6a054)) (.fork (leaf 0xf61cc3583b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xfb5ef25c)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61dc3a873) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee1cc33863)) (.fork (leaf 0x110197) (leaf 0x2bd))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11161b268)) (leaf 0x3b03e0700d91a83204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 27 6 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1ce1dc33827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xba56d236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1dc39837) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12c8a8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xde1ac2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd95ab248)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10c611266)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d61bc35863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xca58d240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19222424809)) (.fork (leaf 0x14624c41803) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1288a0)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x116e2626c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ca1d432863) (leaf 0x13783e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3ac668cb)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe75c738c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcd593242)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xde13c1780f)) (.fork (leaf 0x19226444809) (leaf 0x150870))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239471865)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c470881)) (.fork (leaf 0x1021e434859) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12d82a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb035e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb5563234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfa1d432855) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xee5d53a8)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1b43282d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xee19c1b827)) (.fork (leaf 0x11018f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1d21a432849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11f88e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61d439853) (leaf 0x148689288))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe25bd24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3345688d)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xce19431823) (leaf 0x113e2026a)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1a432825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x720d412815) (leaf 0xb155b2b4)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1d439835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeadce252)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xda1ac3282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd159b244)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19a2b44688b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb215429815) (leaf 0x105603262)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d239c718c7)) (.fork (leaf 0xe21a433829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11e88c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5b036)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14c868))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12e8ac)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021c436831) (leaf 0x145683286))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xda1ac32863)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x110e1a268)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb956b236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023f47a8ed)) (.fork (leaf 0xf21dc33837) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf25dd256)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da394668ad)) (.fork (leaf 0x1de1bc35867) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd85a9248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13625c49883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x133836)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf61bc35863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x120890)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1322240c809)) (.fork (leaf 0x14622c41803) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xffdf825e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x14585a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe45c1380)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc5a8b3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13683c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b85f)) (.fork (leaf 0xda1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23dc798e7)) (.fork (leaf 0xf21d439865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1298a2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de3ac7186b)) (.fork (leaf 0xe21b43584d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcf597242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13623c45883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x103e00260)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da39462865)) (.fork (leaf 0xd219c32849) (leaf 0x13c848))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x87)) (.fork (leaf 0xfa1ec3986b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf85e925a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1101ef)) (.fork (leaf 0x108a0f) (leaf 0x143856))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdcdb2362)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e27c4b893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1348b8)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d6394718a3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11b806)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ea1d432855) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf05d9256)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd65a5348)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1a224447889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0xf61b43584b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc758730c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c861) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfedf625e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61dc39853) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee39c5b8a7)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x114e2226a)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb355f2bc)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xea1cc2a835) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xecdd2254)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1da1b43584d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd2d9e33a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x15a29416825)) (.fork (leaf 0x10f18d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x106e06262)) (leaf 0x1ea3746a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d21c434865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc3d802fe)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x79072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfbdf025c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x146685286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe05b924c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c440871)) (.fork (leaf 0x1b22644b889) (leaf 0x63e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x111e1c268)) (leaf 0x1141d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(finish h)⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 7 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee1dc39837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf45e1258)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x12581a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2644a893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10ce12422)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba1340e80d)) (.fork (leaf 0x18628c41803) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e61cc29833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c678c7)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11762744c)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18222bfc149087915f647e88e68af72544147807501a515e632886570a8915de14781ed050515d617f86110c6a18222b9c1e1050d15c639387b88adf0a1c4dd82808adb1efc50187bc8ad706f44aa456991ee22e449d456591fa24041d3456392a2020414780d28ac320f441f82d68abb1e1c3c282f88a9b256446287788a97246c4af450d8f7e1ef4501892d12ba0f8c28645499006202c4b545458f8e15122a3c7fb0fea25aa2a2c7cb05f114ae18982d289ab171426a895a89db040c08282f689cb1df44ac44d792a20f3403b80ce89ab25441e68085019d134e1c5838905a50e8e1b6837305ed0e7e17e83a3073e01b2268cdcf1bbd0f6e1ed8c2e899f0f6c61644cd87b630aa265c3db185113061ed8c2681e303c45a244bf81e22d0a25cc0f1168112c60788b3e895b03c459e432b86562cda251c32b166912661958b32891b0cac598448186562cba1a6c34d163111fe1a68b1688f70d3458a446f869a2c4a236c34d162111961c78aba88c70e3c55c445f871e2ada21ac38f156910ce1a88a9886f30de4544441b86f22a1a1bec37d14f50e461be8a78866729ac1c8833314b9105e1c88a58882b253c397441392961c52208c94f0b4510364a785a08813252c2cd408f929a023a202c72910e90fd640487e887bf254401e80ce87bb31043968c4287b7308c0008c24872b06e44aa437f918a25541aec04d12b10d66420884305ad017619e805d06890d3658682ff161d0cae5958b2d029b25540a6862512b90ca658d899f16390c9e5a38b49064b06044aa40f196720c0c59d40df81be2b92005c00b15ea2b94192800b07060e3c57a80f115562aec566800b15ee2b5456f4325957e265c56040f195ca2a844c78aa280170e54078838f157a0e0c557837f153e0de45478329064e0cac1a68359064a002c6ee8ddb143d002e0058a2c864b0c9451d435986b229121a6c34d14a50cae1958a62864f0c9c539432986ba2a02078c38f07060d441bc837d15a22b4c55f8ac115762aac5568aa115362a2453d80f106660ca452d8a5d14ae292c10a8a4881e329ac0788a64872b2b5457143918722291c17d8a4887230ca4525438f95620c04559438386a20dfc54e435187060e3c1a88333065229b45378a6714b6297452b8a4b042629221c7c37d14f90e0e1bc8a8a86ff0dfc1be835d14fd0dfe1bc8a8c86fb29d40018a7686f32a0c17e8a8486bb0c9c1a88a70864f0cac1938a6086570d341958a50869b0d641a68a4286b30d641ae8ddb1bb228721aec00b14550d661928a3886a30c9c1998a5e864f0cac1938a4e86570d341958a40869b0d341a88dd91bae286a1a8c00b14510d361928a3686670c9c1948a4c864f0cac1938a3e86570cac1998dd71baa2862199c00b144d0cae1928a3486530c9c51e83290656374c6e88a148657002c5114329864a28c2193c327065237546e98a168653002c512432794660c964a68a2e8017252451040098012279400543178012278c00543098012278400543078012277c00543058012274c0054007801227040054005800a25ec0034303800a25e40034301800a25dc0034003800a25d40034001800225cc00142ff800225c400142fd800225bc00142fb800225b400142f9929e252c4b342f7929a25244b242d79296253c4b142d3929225344b042cf8016251400442cd927e002a165c93700150b2646c800a858f235c00542c391aa002a160c82100150afe40f800a85731ce400342b78e6e001a157c735000d0a9e399800685431c14001429b8dfa002a14bc62f000d0a56316800684d718ac003425b8c52001a12cc627000d095e2f18006849b177c00342498b6e000a123c5b5000509162d98002848716c400342418b5e001a11fc5ad000d08f62d580068467164c001422d8b22000a10cc58f000508562c680028427162c0014211800e1624002420b800e161c0024209800e161400241fb800e160c00241f7800e160400241f5800615fc00041e3800615f400041b7800615ec00041b5800615e400041b3800615dc00041b1800615d400041af801215cc00541ad801215c400541a78aca00220c4c561001105c62a5800882c31524004415f8a8a00220aec4d70011056e26a800882b30f6c0044157861200120aac3070009054e182800482a30c0c002414f860200120a5c2ff0009051e17e800482730bec002413785f20012093c2f7000904961678000823b0b34000411b8596000208cc2c900010436163800082030b0400440f3857e0022076c161000903ae0af800481bb057400240cb82b60012064c159000903160ab8004817f055400240bd82a6001205dc151000902960a780048147046c00040a18232000204fc0a5000902760518004813702840024099813e001204bc09d0009025604d800481270264002408d812e0012037c095000901ae049800480d301ac000406780ce0002031c06300090186030800480bf017c002405d80ba001202dc05b0009016602c800480af015c002405580aa0012029c053000901460288004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ede18489308ef31de44ac455f862e157a069c0d312a1179618085e48f5f000416847818f0225623bfc77f12b11dee3bd89588f5b0bfc08f43a5874a256a1d4c3a912b50eae1d5895a875f0ebc4ad43ad875a256a318c3030c611eae17e806c819b03344a840d781ae2542067c0cf12a10346068895081ab03544a844d985f600aa0dfc1bf12a90c2e002830a887f10fc4ae4447888e2572222c44512b9110e221895c82c70c0c0b14307860e13620ddc1bb12a906860d089528337066c4a94065800601920cbc19712a506760ce8952833f067c4a9460985fe1822162c00705890d861b089588c9319244a946438c86254a325c64b12a5191632289528f530c5c49d436986d225621afc35f12b11e9e00489408f3f23944af479b91da257a2b3c8e912bd140e473895e88f7140c4af445f85fa16ea22cc0090acd115622a845912d10df623d837d16062bec57c810b12a10df622f895115aa2b641be8abf015e2b023ccc1e1055a0a223c9cce30d0a33920ccc19912a50c6618c831b05a51e264af891d0cfa1c623c2c65d0a891df64aa817b02860e522d1c1d303750fb61f682d280c700242ac856680af018c02b85a28e871d0c534451d8a3a368a3b9c51d1b41117e22f8aee8e731ce454a41bd837a2a923b8c8bf113d1dae4ac82f5098605c2115c227134208aa3b4cd7d118e35fa3afc13101da08a23aecc9506ea325a35dcbcd0d762f3a3adcce30f9a33923accbcd0d7a2f3a3abc33d02960cfa3aacc090576301a3a9cbdb179a2f3c4df4751992a1e2464b474f92be223c47344bd92a2033c4c880cc896f12f44ac88cb096e25723a6c14908891d2e1a2897f0681028e05180a107291d2617283a68e8f0b944ad4745915a22620e0c1c112a918ee47b88f312d51656172852d084d118e3e487c512d51106170844f085510ce4a880d712fe034a1c7c2e50a32109a1c1c4bb02d6122a1bdc6350c760b5a15dc2bb12a9080e101820105a50d9609a822486a30eec3e6895a869b0d944ac432b8c7a18fc16b432987d2125421340f18882257206fc2fb0b29036e31086b50d5102e664a837b192d002e194874501e20cac1bc8b29069a118c219800b06a20e0c1c78b0915f22c2c55f8ad501b62afc57c8a910172254206dca99155a037c55f8af901b62a8206fcabb15522ae45678adf01be2bc2219c43315922b5456e446395aa118c56f8af300162c2a3a2c32716a50ca65b38b650e8a2d541948b568e8b0de459284a3097e11fe1938b5086f311fc3a2845f15e60de42318ae08e8b2c1c22f8aed15ca2c1457d899915f1117e1bc8ad515b90df61998ac486f30ccc2198aca8667117c3a2874706f20df43a183328e8f1ce454b4745837a2a9a3a1ca65009e299a3a0cc15000e305a39fcc4f000a314239ecd13101e34422decd73095635d228ec5bd1b3e14746ce45bd8b7a257a39dcdbf062e3702232cdc700123722231c433159e11940de8383155510ce231873b0e7210ca39dc1bd15511ce6548895101062a4a1eec739188631041ee82f512b91ce64ac8c410e56310a39bc955039601042b541bd9542175c55141b992aa06e405d81bc8e6b0be418082f68e67257c47d866b11d51cbe456889c8e5b0e1c1c082f68e3323944af45078a0e257a38bc95907460bdc021859a8e2b257c48d883511c91c46416882f05ad191e32389528e070d1402e842f084e0554381470591f22094476470381960bda380c7290f811bf627682f7006e0362129c52504a6089a027c04f12a91bee227845105ed1be605880b305a5126e20083ff05a51246248849b12d105c64ac8365130a0da20b0c00502e2058418546f792b61eac4fe87ac8deb257405e80ed08851bce3d3895a84a3094417b46ed8102033a375cd5711063562371c7d70fb20be2112c225131208a2174c52f05d2214421445ab825e16aa370c451025e10b236cc2b10d9f059c2b746c9888e269422046a381fe0be400284ec8d2f17c43f4465b99721e5465d46578cb6195c4b546938cb2197c4b545bd9b3a367c2de88ff12b51a163ea87d105f11a0642088988cef268c0df4675907220dc16b436386c62562339cb83173109565e68255179d198e3d7895a8b430fa42d046618f8227ac3df46518e4e0b5a320c955038626942b5462f90ee280443c462d856203fa309c6130c1118ae6c383071b1118a615680fe8c4f0ad407f4625901a15b2303c98d01f1181665b8cca860b34741828d1e8bbb36a42ee45f9856203e22f1c9d10a1117861f485028bbf256425d83628b7316e46d945dd8b7236c22edc30912d5176648b890f12d5174614089b504f909ae4a9864704d619122e4c95909760d922e3c955097615aa2dfcd5708a635622decd9d0a5e367a2dccdad061236ba2dbc6850d060b5a2c1c583123e0abc355825905f116d612b82f88b671a0433f82d68b6320243df41c3838625522d7c72d12b916b6488891912d516ae21589c7085916864af81e70b41168e0a484b50389168628d85088b3b20243f8459b92b20d9c4e4836286cf0d9c4ac45938cfa257a2c8c2b1050d163e33e85828b1b14144af408f8bae023a2c5c311061a0b4a2c4c95905f2157438e877e810b02142e3895a8b0f109c21780cb089e0bda2c2c955029212d41ca452b862a14aa157c7b9055e1ef22c1c91f0d49160617f86750c22) (ReplayFast.packedGroup 6 0x239c39e85b910b611fc2ee84be92e7112c4b4497185221b624b7c7230e1620b43e9496d8d6e0be24b3c6b70bc925864b0895c92cb2eac5e049638cba190a4b0c44b095e11124abc6b70b9a1aaa4a7c54505f21c743e0494d92be07b44a5c51f08f5252624b838285470a2c151856e896f12dc25d8778928f127401d833c928b23243d34943914a2282495c51912551d5e4a9875711fe066a317c62f12b9250615582888c6f18dc31982d6908b165c06f483b87ce0f9416943fd908a257c1fe883b12b924fe0a287ac927b0cfc4e283429277256c2e0890d1271184e31986129273256c3898568926f209c41482d6926b1c2c3e949338db618e436a49318d5e27bc35543ed904e0fb2297c52f0a32159a497c87f11020be233bc9550cee15aa495c52f0a05248e31c88ad11450fb638685c287d70fac1f646ed92a20a64376492192b6147c03c83a6922f07fc0fe82d29227254414c8075019d244601988ea921f0b743d7490182861eb21fdc3fb07f20b4a0cbc953095204cc0cb89a9033123fe0e381cb05ed23b604083a691d70b94254833c8d931b244ae47458c721d12474c95f11f220ac28148d18062060c26c48bd8e461f4a1e7c7fd079e256a429c7fd0ff2254424e803b067d15a64ad87f90de50c5e3ff83170dce15a241ec95101ae262c068483380fa034a418cd371a99132e6968d09099520866738cf8903f32fc66c481d997e334a40dcc9b195d20666378c848e8331bc645473f8e821cfa409cbd317cd203e5e98bec8fdf18ac5de47dd974e2ef23aacba7178512b62568b98864f0c9c5ba473b96b62dd2260c32716dd12365ad8b6e8837106c4298ce888370f7441e8cd487bb0f744198cc087bb0f744188cb087bb0f744108c9c87bb0f743aa8c8687bb0f7420d848d098230e21eec3dd18e1106e39d841b103e2ffa39dc73510362fa239ac71b10322f5238dc62b10262efa315c62b101e2ea2315c4ad0fde2e6a256c481095a2e12240c32709022dc2193c46d064e2d72015c00f001a0bec024858b00550e1e1c3878b0f1a0e0439a45a9903a16a22dec8d10e35169e49a85a6872324cc3ee42bd926622f2048c2bd01210cce1998ae907221cec580446d866611b43158aea8a3b16f428e47438e861472430c5bd10c1239e3a1886091cb35546b248e39aa63592470cd551ac523666a98d6291af34cc6a148d59a663502467cd01099d232e6708cf4918f337c67a48b999c233ca44eccdf19e5224e65b8ccc91233244653488b9926329a441cc91195121ee6498ca890f312e463d43db97e60f6a43bcbf507b521d65e58bde90e72f245ef486f97962f82434cba11765002e0058b9090cf002c5c7433390ce0ccc563486795862b6a232cdb708c912fe6da8464894736dc6dd447f9b6a36ea1bcc37916f1105e1bc8b7680170de40058b7a86fb105c5af437990ce11fc25f84a306fa0de45934867882e2d8a431c41716c111966dc84648b7336ac2dc451d9b361472430cd990a391dce6cb877290b736543b945bd9ae216f23a1cd6f0b791cf66b587428e7335a439c44cf9a1e133a266cd0d09990c1668583050e7a345a182c3051a45214e668883d997a20ce656883199322086641875587ba31b225ccc3f097112c661e84b0893330ec24c473f986e12321eec4c10eaa1cfc61a83dd18891cfe39f8c528eab317c63043db980a0f6a237cc0308dd10d660084348e832ff420d44c1903e13043a08bfb0eaa302a3a0c7411831207e5f2881b97a220665dd8813974a203e5cb87ef970212b65b68481864e2d62236caff07210c9e39d8327095a120458f8afd08d90c9e1938b4a8e772b9c315cac315ad06f652b81bc89a329540de446589a2119439d8dc488cb11946e644d189a218ac39d8dc28c5711946e545bd8c5636142de8d7a8c5718ac6c747438e86360c2de8d788e8718ac6c647398e7236042de8d768e7318ac6c544cf899e1cf468d44cf860a349a266c4cd0e7a3462266c3051a49132e265873d1a29132e1828d20897312e426583dd1899132e39f8c5a8973317c63444b1896212e41ee8c4a89731cfc62c44b198be319a24cc49909620f7462444b18e7e315a24ccc5f18c91236246849907ba311a24cc73f18a9123662f8c6287b70f6c2468755182512363a08c2088df133c2378755182111be3a08c1e886b133421a8755181d10d63a08c1c8837132c20d87551819106e3a08c1a882f105c25c837d1646126220bc327169d0e461c884b1091a11bc5904391864e2d320dec435037a1ce420d8391082e1d0a3f3c03d12a11f966838d050fca34141e78d068fcb1ff44ad43d987b220644ac46a38baa175c2e686a28e4b146c29888e88a7f14f429f870112b9047e17f817b0286047a383c28d026608a22e1c0010e4a1c1a2ddc2fd0b8616ea036c2fd00ea01b23a3c8fb120223f43a3842e8fc70bfc1f38129023d1f8617e80a9011601b2309c2ff0c2516ae22885aa8e0b1c144af42d180020b6c1f282d08faf0bfc0bc8145023d002600489408fab229c45f889c8dff0c3c1fa89588ae70a3c2b9405580be015407f46078fd627b43f8450b84fe26ac141450592be142c4dd850481fb181c07e40a78602029a284c50912bd1406280895e887b10f44ae4007800e1bfa326c64d12a50e9e1d3895a8fa7000438347d190f625723e7c87712b9))) (q (ReplayFast.packedGroup 6 0x24624e1c187001a0c5401889c2959b00c419e4455820e042422a84ec959717bc552475397ba1d4c5db8bc0954b20343f4425383c2094a382c91b0e0928161ec87e893870b4c37c84d88d8b28144e982f88b5f2f343628bce85eb0bd42d745b58682270c19f425984b21aac2da87ba951315845444885815202ac169445388a6119c4ae82f7110a2a92564c3c912d12b1e6778d5f19fa353c2668ac594de34f2561c4bb072922d636e88b50f512af64e183aa957717cc2f882d69563256c1718ab08ad302040418568932303d44c880f69573175c3dc493f82f624fa55bc8090f712ad633e8ab3923e23ba558c95b075e262c1d445df809a177a557c3cf0fd503f602180fc8107020c4a84aad8ce223f44774a8f951e255248ec67d123a23ba555c2e706512aa601b8988954f04ac1114aa580060be2551c2e50e052a8639387d2953f23ec47745f58bea2a1c54b498392aa06fc4c181c0953b0a641114a9b879a251a54cc12b084d2a5e4a88037079a035254ac3cd0f592a4e45988a28e0320243804a91806e0bda162c10705892a3e0208a8d856a0e52545c8251513246c4774a87820a254236fc6db0dbe066a542c2d905a501be07c806f01e92a0e63f8959193e32843a88c6b1031150e4af85430acd2a0648e879e94ff033c04a80d08acb0b942b247ad85ca125419e40c984460324113434585be0d1209dc107021225a2091c12302761eb253ec9530c3622b432245e192be14642f04595892a165253dc44f05c2109253cc09b012a0882395c953026600cc0b9819885eb1cac17a895888db289c23649cd867627341a14a778a3e0e9a4dcc8110bde1fa24bac3cf07b21fc2467c30305f10df63b48b6b12aa254c5ab89c906fa2dcc5c344d189a226e23f3c4d112e91d0e26887428fcb1f9446744cb8fce1f94265473989a21ce2182c7e50609218e3b488628e7f267c39f4499933e126239ac769037a1cd45f644b1933e12c243cc99f10f1105e3b4841694eb1da41be4327837a1da419343798ed20de21eec1bd133e1da41ee8cd28fdf1da40de87ee8e371da40de871a898306f43b484c094e706f43b4873517cd12b63b481bd095912063b481bd090111b63b481bd08d90cce3b481bd066518ae3b481bd0c562f0a434c00b10d1239e26888e68a3b134428e486189a2218239ec4d10e79235e3f388d691ab1f9c46a44cd8fca1332267c7e51a06133a538c7e71a5d29be3f38d3094db2544082803501ad29ae156857294d311d4255889a94cf17a43f44a6585ee1bec171842894c705e40be82d28d8f0bdc37d82e1085106160c2818705a51b1636386c505f1298606a897d01a5297e25a8145072929760a782f6935b06ec4d681c2832f254c01d8299032d296e64a8387192d296601880ce94af00c449e4a55979a099c5e74a5386e600dc1a14a5192b6020429683a4949f257c33e891f0f3d293648f8a4b8b9a1eea524c28f0a150a160bf82ab0509291e15680ad050529160de876916d612b2521c82b0f350dbe1b7837112d1290640487f2947f0e8c17783688de7020404186f2947b1fe43f5498992a203444c480d4947704cc51d46ed92a200ec1e686ec941314b45044a3b807612a40d14a3992b21d746514a3796fa272432c8952946316e442d85dd146128d628d81ed044927d635389f50d49263e459898e946712ec2648a2f91562282433c08112a11dae0b8876b0b5d002e3b4886714662da44bb8a2f001528ce20b800a92ef27245aa47e79a520ff46954769963604d458e44d18ed225744bb8954837b06f43f384d0946336f42324a2f86fa0de22e7c5e90b9e117a01fc4b3091500b601f802d09b1131626284b5113528b60bf8181113128ae1e7860692e302b44b84a29923a20d44774a2795f6042c57c4247848e085416b40b5816a1faa512c5e90bda0b5a2bac2d70cea188c2ba4a23809200ba15bc82b11dd0a9e15b82a70f8100be01784d89443257c48f8566943f12d42454a1d912a1e7a43ec72910f9286e0bf82b10ba1286625484ab12a60dec44d491985e21eba1bbc15707820bda15cc37705ed09f6155827c80132464004424d8f720ae43e0824d05f1285e48f8a158baa1ee2505cd5f1ac216fc6a28d4a941302044eb4a0796fa07745bf4a05979a1afc5e74a0396d61232500c4a513fb149c2af433395aa0cca4f8c03d019d27be64f89ed98e632224f4cb7d0caa2dfa02cc0d300b2033a4e4cb7d039e2dfa4bdc97b12b103c64ae80f1139211124f2c9530c2e195432549e38f96172c3de49e19a72352a360c6c105f1277e5d18baa93af04cc111428185620a024e9cbcd0d822f3a371cce30dc6339212cc6ab04b21a92004c8c9001127464598898938f1c243e949c1898a25524dec1e903d60b4a053c089014d13964ac877b13fe13924dcc95d1a8e16fc46c8d4f1abe25d22a1c91b0a8625724b9c44d12e526de3e0824d0f7126ae149828b12d1182e30586088d671acc4d549b58b820b5a042c085019d076e0ed830693670ac407a49ab8d7225aa4d2ccdb19dd268e6778cfc933f30c41738c3293370ac413ec17f04f90bce17987ae8573256438e87c105721e024ccc9970a8a1ef24cbc9eb0b9a253a121c6450486192a4cac8a7116225aa4c7c37b1131263669e8d4f1abd25ee39488c50f0125e61a882f692ef35f42628d7e92eb) (q (ReplayFast.packedGroup 6 0x2894578479b8f361e7a06bc9511312035c1e786f296f304a42134435968210d239fcb410e7d11be5a0846e90ef2d0443b43db96820f6a3cdc9f70f3514561e786068a23144428a81cc96ef254401a883c88930524224457d8afa257a5bac04d13652dc64178b1096df04c4228842c93bf2f6c3a986bb13bd1d16417874496db14b41114993879e1faa142c9290ba61ee213ec285132609f2552cb7d0cba2dfa3c6cc950f1a325a4f3c25517ad145e28b855e910f1fe43f84453944a2a9215ccd571ab2221c22940b9992a325c05c82b893c723e4545464d8c9a279c325494f93c6253a5b3c5f307e92d9600282f896c7025457c4b358a8a2cd42e6856c96c30ca424a8b5d819610ba5adcabb0fd1029e03d80a696970a3404b45c992b20e8c2e449858bae1aa22bfc4c9118a15fa46fc08901f516ee4c08aba86d31fe4303411b92b20da44c2834c82332d2c08c84e709fe13dc1c4895b0002046c5ad8afd0b75046e08c83f512b2046c08e88df12a92d364ac84c3009a0d7a5a5c0ad12a1237e0268b4a823313fc27b80af023217cc4a88a4912a90466000891f023213dc27f80af0b6623bc4218abb12a229244aa412592a20a3c5af411996ba02bc273838912b623e446e88fd000213dc27f88df0b7613bc08c811b023a04945b08abb12a20a3c5b18b4d026a109c49f4b6392b2167449f83cf16be1fe43814b6196ba13dc27f8951015e29244aa4b5f92a2040c57c4ac987a62b225aec38912b6139c47c88dd11fa000427b84ff0b76046408e81250fd628f41e78951051e2d743818103015a2be25a6cb4d0c112d76255849511312b4e31186088b772d7456986390b76254a569c95115a602b4285895496bb02bc5ad85f112a229244aa4b5b86f60cac4a98955051a142a5acc5f106552d4e3358a2896932d244ae45bb8cfa0cac2e981330b76088c14c895096a317b45994b4f899211ac44f4b4d829a188c4aa895d098610f25a5c9590fd20f641af84c9098612ec4ae8835112d2d26261857e968f2554155817f0b092d164af882b12052d0e35c86a896832fe414e8bf686f30de45b58b7288a7355c2298d58899313244e08959118a2572511c9530db629f22bfc95d0a7a15fa4a5c95f09a6252a0bbc177144517ae4a883cd007612f22d0c5a112bd179e2f385eb05ad07360e681c912d127ce45089f3112d2cfe66d8d4f19de2c74562492596ae1cec4a98b87171227245b4848c8f4f24943d34b3d815e1fa24a0c1e112812cee14786f904fd2ce61bf8394966f02041114b358a8a0be439087c0966720343f449bf979a098c5e7490391f2235a43ac9030f6d21be43a886f179a2f3c5e289bf176d29be14789fb83da0a2246bc95f0a0627ec3cd47e58bce17ac1ac47d782561f5a267c7e511ad126626788d6886b10d424c4417882e2e2a1bcc3791719235e53788d6897329bc69f44b18962267c25c8c7c966312c463c4b0d896231da266ccff099913262648954853b0a744a84919802a2462577c1e315dd2b3e4af81ef1501286624a8a189557078c5864405880a2572476c95b0a5a23b252fc70d1555150e29e85429487290c4af4a3b853228ea511c0ab144528060bd8a5e927f125425484ab12a618e444c48d1862a23423a6c95d0a7a1d322bac1f50ae900be023802e87f30fe456748cf8f161cb43c688ce88a711a422943f787ee24fa4d6c9ad12a9002640a800887970f2c5004b2f8cda1844319860888270b9c2094a37946e2dfa39dc8630e752cb615d86ef0add2cae4a881030ac520ce419895095fb19a457e43a18742027456c4b2992361e6a07bc2b101ed2c9e25284a112d12c9647e85669647247c2b34b218ce2140a05bc0b70f552c7e4af855b08f52c7667e84cc9637012c26c4b1992a200c406a491987f6246258bcb1712bd243e48782d2962f23f458ac66b14412c4e48f87bc962318543044b0f906a257a586c1b50e4e2bba585c90b0f512bfe4948aff12b92c261ac8ab2960f10a4217813509561912582c1ed16052ace47e8ab296070a3c1134ab38cd62aca580c0d5132603321f7c3ef07e20b4a57fc92d123e14141f1895e95fb17045684afb808e18b22bac1b70366199c2ba40af815e254246ac7e511a900be0558169005d1bae375895c95e72bcc3ad895a81f703ec4c280fe811b01ac046822695f3254403d843295ef208c462892294e333ac182ca7119f60c122fccb7d0d262dfa0efcb7d03be2dfa04dc04d0bf1026604c809f044d025604a809b044d2bd637786d48f0b2df45bf89e90f0919ee33d867905ad029e010801f003209440534af399c60f046724af190221fa2483c9070f51268e66d89a309992bbe388870d0fa5273e64a89cf192d208641084ca95db27a452d4aeb8dd6352c69a8d3881ef013407b4ae992aa05fc5614a618be617c433a49818c7a20e444b454d92b21ca42a641a192a606844c0819e82832574228814101e110164628404845305bc0b982d2822f29844a8411392e6044c08b86fa82a7054c17b40978446025c1144ae799c60ddc6724ae3976e1aec5e08bd688db254456a846c931b1cf4537898c95c300d456fc1cb03452b76404895895b70d643e940a789da029a128c24f04a12b664a880ad0ac52b5e21e814708892b4e147895095a3174c22f4759979a2f3c3ac86c312d52b3e1c482d9061a) (ReplayFast.packedGroup 6 0xbfc55d473f97461c6c5cd8be70e7d25164938944938702244c848e5901a17bc3f6425f8f961efa12ec25f04ba0dba15bc91f056d135e1fc84d705a521de25c8d4f0b7e357c4728a308faf06d40f18ada8c1b20e4336860c87cf0f9c0f487d6801f004400789c2896321dc25843db87b612c243cc87710f116e61ed8878894716e4251447f8b7211fa449cbf911252e7e5fc8cc8973b2fe46634417882e2e7a1bcc379173d11be5f8846e97132e245ce4b07900a2c1a282c50512bd2d4e4628b5297ab2f544af4c49901225641ec804d06c52bbe0da8aee9233004448c45a787e2169a333c8290ccd2e860558ba0969f12ac5a74a0194022552623c6791052188c309440d809e103220ac2f50829279e4f38ac68a0b147c2698504806b00d408281cb008201925d4ccdb175129063fc8a40920304ec480896881fb041407e4c4583e6310e03a8222988301d43f04c3f99de333c66d42eb85d61eba61ec4ed01f101c6043807094e705a40b282d28e7f29cc39f4aab95560caa318c6311aad30ee33286d498732f5c4074c37999e335a3f3c5b713c51cd666787e6886b1cd421a4c3580de0e8a619c80912f50d9e4ac83a305ee0bac1b349d78a36275a5f6c3ef17d930c633987548def1ff41e686f698471fe43f8497d80ea0fba0cfcc23141906760cf897d03390df61be8b9c924b24945ce4bfb99422fea611c8ab0c7e308a55fc95f06b22afa268cac509a105be1fe83e3157d04a64a9829102de04a2617c6bb17ad26761d1874a900b10bc4ce84288feb1fd440287f0985b0ac414449c78656271a33ac675112d204e409873e90ff00e45e1471f92ba21fc38f87d08b4f05942d34c2b856a03d2019c03306812ff625c8d4e8823013c20848139826204a333c66717f9276621589d908491da6635895919021d745a04731992a325c3c6876887230e443984c2996ea255260bcb5712a62a0e4aa8b6b1392305a4e7cbfb139e2a0a613cc89183928f655d8a3c984b2b1c12a8bd698471c444504c218ff21faa0ccc9530076066208ac1150225307e2558bba97df2fbc237443187c61bec2184b87970e2e72506c89b141a225a1a2c36d0689240e4af882b1205145e2a885168b9f12a421845c18b82173a60ecc9f17f5306e03d83a298332abc19e4c17891a19ca334c1f103e60b4a2e7c6690b9d29ae0568a6a8d6b0db418546319806356230cc6211102186435a86308fcf236466d87e6982b19cc5d64c138ce61f725eecbdd12bd1dce39c85dd8ee6177240dc8191702206a608cc751911303e64f8bfb198517662ec88ee8343254c146816703412f964cf80050d892b1e5d68be48fcf2b1c3f3472b92a60a343954c0b958a364c6054be5976e2b8c5e08be4981b335c5384beb97d610d2038c0710f55302e6a78d5f14631cf45184a2f904628ba4f7c9ef17f5302628d813309520fbc2134c0787fa208c602c4a917d9300e233846905ed300641188c5145d2ffe55d83f497fb188c5884bb5808e02ac4684b53906a2a4e31c8a9292030aa407c460d8c1a187c5c645a783fa24022cfc5a70b3d23f647e8b52974300c40154a9990121fc23ccc0ad051e1e62485c51b15312416485890512d52e4e41a891b15592d0640c881a8e131c2455047a9843219d2373c6e70f512c86333866905ad2b3e4a8874b086605542764abf92be23f45904a4b83da2b3a4a7c817129d29163e58a4a93df32044ac8c6b0eba27ba45ec70d1179267e5e68267179d216e18082f88ed31e2c17c44cb90b6177220dc53111f2109a0deccab157e2e4c5a084cb133e06f43b4841b19f1284e5c98abf1489134650984d08fcf284c3f3481b9956206a39acabf17261cd2449ccab112518166558604864f2afc19343dd99562afc5c98b4107b91fbe55f8b930fdd1c6e55f8b930e35130655f84c094e72afc5c98a72895b2afc5c984ac89032afc2404333957e0cca339cb930ce518ae5c98abf0c5521a65c9886880172e4c0058ba1176916e650985b88bbb284c2ee4bfb995632ca5cfcb93173d2e765c98b9c97f332ac65a4bf78a62146c2814bf58656228a218c1330a3610c25f9c7290fa125b635a896c97db04cc28d84269463284c4308a3097d30ff441a8a1f12b92f9e12a8bb697cb2f645d187dc97c322b431c88989383270425a889697bf2e4c55f84c10ce625dc256480f901e10d2094c953007604a25eec8350f112f5634188430f3d2f4e4e5833a8253254c0948199895206625e8c12b16d92f2e455882b11312f2637781538cca24ca029c05300be1902030c09d00c2054a5e1c4a906752efe0998b6c977b31fc4e78c80942736944968da68ea72f1c3a94871829a24b443880f08bbf177c4ac492b8a32257c298892b1426159a133c26704c60bda5cac16d12a92406094890097272e4c0f78b94977710bc4d0842a977309441154bb380be0bda5d4ccef13192e9e5628d4e959b0f345664b99879a2e625d2c2e506512e6e409873e973300dc1a34b9792a201f41e6811695832afc5728a2709011f4e3e982d688db11b455fcabf015e2b024f3cbad1782279a5c8cb0d1919263658e898c971f19b433782d684bf0e8c12f836e8cc7256c3fc8662971b18f43044b8b85c211044d0842e970b0bdc171858696ef25440828b768e5b32543968c96970710d45eb8bea970332544678c9696f7)))) (q (q (ReplayFast.packedGroup 6 0x1c92636c95918da0db43a541bd87ba20840de8d1b8eb632ea3c4c95d0f120bda68cc2f705c2161a68bc44f1715345601b806499bf254401b810501a130be6178bf08d0b337c5f5429590121982133c35106ca0a54342826695732ae407f4d1399da0c12688c6fb12b92a7e3388a9e9a1f0ad446f4b6185ca2d82342c0030d09343640685709a1725441e680310979342616e84269a0f0bdc1d182ef0235341614c8b369a07255447f82f7027e260a680c149056a092a2e1c5f30be215842e182d699ff01f408b4ca78632329a5bcc49716f12a2e47d8a8a99fb25540b584bb11b529b605789510532032453682f6996f32dc4af4cfb92aa12ec026877c99f30a7436d85eb12a533d64ac84c906fe0d7c679c9cb06c1129e1e884a699d3226c508ca11113101fe03f809907611b3e14886ce9637298c58d4abd92b62af41d449c390c625545b58b7313852f1e5d58bc713bd339e4ac88090e521de2670c2e50761337e236886316e62e1c5d6862b185e10d266cc95503822b5c47f4cd5915a226223dc95f0a360f8c23d4c558bae1ef24dac61513691e2e3c5846e8e371c6c62a479988de1e645634c2b811630aa0cec19d12a52a7603a8a9c89832b9451384c080f3003426980790f5531764068c5c940f2df45bf8955140e07522ffc5d70bfe03d2540c95f0cfa2a02669c67d0f3d334602682b1140a03e2666c95f12361e7a665c1eb149127f60ee864691b7072c02286768c5f256439488170ef1129e25389fc8553236c46e862e821f1bec4b980410552043c07c4cc992be156c4a64a47851e07845234be792a2020414c85ea920f2b544a88ae5144e1cfa43bcd4710ee2572407c7fb120d10d6236886316e62e1c246867317e22e8c38d843517ce203a660c2f50879049e18781268ddf17bc3774cbf82aa051c1b04cb78a7a16323c4c6fb0e4b0bbc2234127996e049c1fe83e112ba1e22093ccb712be049c41a8788824f33041fa895112ba32dc4af867d197e330415881271646247c39288f9198e32ac02684bb015a177a663c13108a210a2660ccb70be6257c2f88359149d2a4e1ac8a92997f17bc40687e8953b04cc54e45df81f2177c2764cbd82560b4a65bc88312a1118622e8461027532ce27682f7010e03ea05fc0bf0852031405281c496bb2d742134c1b99660b4a2efcc1b0bbd02fe07580bf038932d62b08ad2996719a44428070996327942b54c1b826e0d7a309c2bb0c2513660988c1a815702ac26c4c3b92a232ac4c849ad827a26b2377c6ef187532be2f78bc8995b181444e49e38cfa278a247c48f06e21d2a655c3d90fd109761b6837304b932a6334894a994f05dc1694ca193d22a9417c42618db6186c325425d84c2097264fc2f502e1326e37484628efb0ad43be46598cb2260a64cc337067212f232bc7c90cad29164948a4499070bbc17b4b2f8c462cba093c30f024d2fa64b984429647257c33e8b2283ab075417b46578f8a15142cc8656964b257c3388b2483a307444b447058e0a257a13dc0cb0441049e4a88be904f6049c64183d912be247c33e879f1082210c64d41279906257c48f867d0ace23e44e28c99009a14c43cf83fd097620d44ae8b6f0562049a64ec71512b9326e55d87e897d3320c4af891f0cfa1e7c4e2817f17d132664af891f0cfa159c2f7880d0baa2c4c3c887f2818f031c0644c9790221fa264ac2f7074601141b54c93856a161257ec5f115f9324640685ef0fd105ee0c1817a8c2705341ca42658c12184c09a842c84c3099413082f68ca7194c231430783a60c1a4e1ca0312ee2e1a1a4c34913860e8a645c13f135b07544d649f9827e071232bc6570c8d1a9e35386a913f1321e0f9806c990b17cc2f889369907220c4a84c7d85ea1ca41a644498a7a112263dc49d0705280e39d8a03171131e62b08aa0987b06e461e4127824e30f2441c55b015a220a63bc131044a03b4216414b85ea1ee2093c12702960daa46fc10311bd279e4f3895c98e3049c0a5836098df0d9456949e7827e1144078424f849e279a305c61f0c1531b6093814b0235019e4a8888505a601b403380c917eb13b4219417b82f60b4a4f3c1310449220e0bf82b114dd1e36455882317e91e2e60b89e68d8b31fc4ac88911106325464b878d191a1e2c58686c517af2f5c2374675865619d2634c3fd112d309639e8cc31abe335c6124b8d961a2e322cfc59f0821319e5b587ee8d871b0c3db4c6581320bda560c95115aa2b02631cca31125318639f87ef18c11d463a88c6a98c31aec5cd46e383ee1b8a628cc5119dd00ce188803298bf146c0f6847a98bb17543de4c2792b232043ae8c26967726f459d44a38d8a000c4cf44658946119262dc1050b0d27fe3de89ff0f75316602784b698af080c6164c55901e1aea629c46f0961133667584cc985b02b46164bf3966232320ffc1ff0fc127ae191831d09791abe4f586ae926f24dc49a82d68e1b17cc2f88abb126e1c3455044bf92ba246c5f9447f88fe12fa628c67919b5313e5718bea989b27fc52248bd905a22f2616c29102ce30b2625c33309192e36646867999462e7230ecccf1039089e28f8081044d183e41786790c1e18745c645af983a2fec3c688190b5e2e6a612cceb1a9e0c1425c48879012221a5fcc6f30445010e021806497e32e8c5d5875518492b6e66e8cee9463) (q (ReplayFast.packedGroup 6 0x1eba6a7c52d049d31be37886b28f5701dc3d545818b0231ba663c0210046007428c8cc6867f0d3c19f4d4b923623ba677c6cd0fd133ae55d83f497b7202439187b8807f0c3c01f45af8e8216ba51ccbc517b5261e3888cd485ab22ac16a45af9af216ba0d0c95f03f206824a3c32d18d5232e37486d490b72a9442d47cf85b2251a3b1c8ab11451ce63e7895c8bbb04f40e3898688ff02b44a842d59a5a12ac16a440b8ec6257a182cc811662323443d8a390c0a2e7466d88cb11aa23646778b1d158a353c6af873d0a3a11fc2ee87391ab6352c69c830519d6102c66b4d9592b20bc45a642eb85d62552120c2410f01363e2ea880d055d28564068a148f9f18844ae888110461f3a5e9c955009a25540a282eb89860e5216acbd31b1d06864af853d094d03de16a82ea812b073c32a8952811b023404a80f6825b008c00f8953025a23fc0d044598a76131c22c439381220e4a6bac36d1ae9363e2558d2d067904564ad80810a3e045205cc959190202e44484d8d809e13241ca4d8b912e13241ca440b98e6102a327c61b0c9d34be4558a108ccf18f43334b119a5e2c42043c08712bd2ce62648b388817309c6614407880e102c1114d89918a225a0ccc953026606626c3c0ad12a136164598d70807f125401f4d8383ae25a2281c5310a32140a475c3cd007623aa6c0c4950976122a290c95b0a420ef41d24adf8ac21d8a329c5790ca500e601c8ade9aff257c41a8b2890ef146c55345e38ffa0cf222dc9550bc618e44a94457999e1d6c66b8cef19d62c74182849910ed115622a845708b604ea6bec135071d35ee14982889af32ef460e4ccd999a25726bbc3cf0c0d35d616f8342904f25540c18047104d35ce222892d0f3d2ece05787e884fb049c13e4709906e1c22075c0eb17651f0e2e687cb0f852c6e05980311635261e4aa81c1130e070a6b8c639142134362ea89291a19228641b88a090b727a442d8a0695eb19f457a4d6f9132299c1ac4d6d864a18e44aa82ab050d157e149855e9ad71c4449140879056021a5cbc95102062e5a38fc95d118a1c7a3c9c793000625e26b4c80918453596171844f1775358e496891f094d33fe0408d1c99eb175c4fa408791f6140a039c073010e1eaa2d5c5ab100933b62988519164527ee46088c90d6505d667680af02ea33d415889fa99eb257c527884310822aea676c5f30be2156c4af8359149d31de0a686ae87070c641c146ad8c462b4c34686ac825f071c09781a283e72e5426481f2947f0b8c1a883a493ef254414780d29337257429e83e302811e1e51f82f68f0712ac24a8a10897f257446284be846708cc1fa44b7906a231444b437583de33d2119c4b705f602bc2f98219046616741e783748ec7246c59489f70f3d127e14789bd050d0dd64a88729101220d44628ce7112e228c3c1830f06ea127c19f874b006e34b417282e105b6256c4de88fd024a0bdc3b18ced090614c463b4763933625522b2c3cd0ac912de462880919fe2d9c4a887291236358c1fa87f1043208543c187790f0e1d8c25b817f12a912de4aa82b1096e01340dc8c4d0f7202b43518d650ade1c526b2c29d052209aa626c1ef051e31326b1c80904661fa267fc8350fd22314119889699db156c594461d860a18746764cf589fa1e7a626c0af0da20a1a523ca47135e29aa589c5cd0f96247c6268b128e67257c4158732998f0f8c4024cb58fd21fc405783cf1881201617b86fb10091a960a681490d49324e4a986370c8927ee14689fa98f70d644e84c79856a01340e24c4192a213b467f82f692230c544884a09853228224d8c953025e071c0ce48bb82d6287a38dcb6f138a331a383c51b03da1c1a20bc41716fa0de453a8b5716aa26c45bf43c392b61f341e14657895622ea204c951007a1022319c65712a50996319826486971c6c21a434986960d2258dc01116351a160d98cb4895b12b434248db83c631e2413cc9312a907ce46d895480f307cc03c470b904e1c2a4d6c8c519e9123e187848e8efb1df44aa48cd935a25522f1c30f18f5140626488cc894f257c2f1850083ff0e2c0ff42d1861a0b4214fc29f094d1abe35786ac8bff0aec2ff41e583ca31020bbc31b02ed25e64bc8ce296532ca44af4d5d803a006450349438046007c503478d917e250a268cd3509a118ee462878c8bb318ec2ec405d892a017208ac11512b5355617386f299a7334c4af4a1592522852181c3030f25227e264889e934f246c3e0494992ba111c4d38442908b156c1f489488bcf0cac16b85e71089197632e8646900b0b8c402497999ca2bcc4bc4d5392b60b944764d4d81321bf239bc07d0df62eea08ac2d9074d044e4aa82b10e6d0446089811502221bea6a4c103106527f60e589fc8b6b12742da4d4385ba10a2692cd2512b9092e04f809304953506462882313e534fe41a8d209a7b17bc40887e89a6f231453088969423284444d4d338c2634c64d481ba9a5f05341ca4d299a52257a696c8ad0076254a679c959098601346798b4c86bb0fd41ae4d2b92be34a65918a0f149d07fe03b81fe9a4f202448d8729136d0b4617882d09a4b0bbc5a44d238d66199449849d18c722742690c8c513e5347e07f80f90bae0f6448f87b8966f0a3c28f81ed166d34760f6851f0191327e64f87ba90ff0dcc43f470b8e162a82392c4ed08aa) (ReplayFast.packedGroup 6 0xb7443383a684fb2344169424d84820932133c6830c7a187c41f83e90ab6182c3048953052e125c45d82a883eb0454169402f92aa00bc4ac8d3f032d03e607c83d9157100be017819712a900be0178639106a3352017c639106a00bc2558898805f19f441a8639112e067446284c9005e25542f78071015e099c27e83f107de162c55d8d850e4e1f5c63681f505ce00c44ad833d172625d4063809a84cf00bc03882670b162aec39387d705ce242a133c02f0bde255446284c9009a02bc2f98abb1b0a236c3938c6d05ce2d7427682b11a3d098e1f8890a833b14c46a5402f92aa20d403880af036606dc17f86830c7a2264255802f03da0bfc038858b015e17bc4aa88350c7a22642558b930d06352c29888f10596098c45f88c3118a1324026891b1b6a06741ec897507ae1fc43c889a7032e21ac63e858104ba0a3c28b419d809a0d7c1b181371366026c2eb84ed0262089431186e90d7a1ac2017c95b0a320674545802f05fe162a017c26705fe00bc1a5426792a631ec13e81f5131601f41f78aa2833b256c17f85190b1620d431e889909560bfc0db81b3033a256c040827d12a62824017826709fa13fc487434b85a60fbc6848305826a2b4a13ec95b18f61d240fa84d284cf00bc169810d17d9031e27680c3018d098e31e8835112d07d61728acc833b07d40d987e7115a256c376895282a30134615407185fa17cc2b0807112b6247448d815100e2256c48d82fd0be61584556846d0bde289c5728ad513860054006866900ea06743f084e713c613e45aa8a1317e2254c127891d11ea23c427d808b174632e4271895504fa34fc131415192b220240a8426388da218c1bc85ef144e2b9456a89c317622f1c005886f08de12c469a8cf70eb6333c05782b51a1e09f407d8d6713a235c43ea8a8716d631ac2558a371a3218c41a58304833b255417e85f30ac201c44ad891d0a62246c55684f912a623d4478867d002a003433480750bde02bc0ce83d91012256402681270faa1ba44d985d716061af4498419d85fa17cc2b0807112b62474298891b155a13e44a988f511e219f400a800d0cd201d40a88959024e27cc46188bf1b6a1fc43748791134e2c0c43586bd0d5d054638087910fe101c6286883500ee003400984d305fa005448d80af03fe17bc13383d90be6247428c880900e2099c4048959123607fc33e8519106a24742f985ef0a1a0bf40578a8b07d205445c9851900ee003400984d311b60b9c1e683a682a30cac55d86230d0a0674346898480e3321c33480710bae25540a8832b0c721c9c46d89530f760b9c3d28a6d07760ea20a8c91b0a3220d448e85f3015e15944ac804d097619f441a86230d0a163c354813506ca0aec68282630bbe03e44a98473090a13b462381508acb2aec46d82e70f4a0f341d34267801a004c26980af04ce175c643426783fe0bf448d8571065619f441a8077001a004c26980151576247428c856d0c461a143ce86a90d1a1fc41e7866904ce0eaa0cec67d106a18f434285750d5a04d44a982bb092e03ec4aa8427085a040c0b582e301d60672286c835001a004c26984e3002a246c057867d0aca2e4c6a585310f3a321c33484f90bae14344a987bb07b227cc17a89ac8acb01dc006801309a614643a444f9802a00343348a9c89c7138c27b84f91726256c03b8db689f3159427c89529b6f256c1e682e5074d1d264ad83cd0e911dc6453877089f313dc0578c870bae01d42ad883509c613e448d87e10cfa24746a988f111ea36dc3eac6390faa225c4618db49b6f1ba435586bd160536d62a385490fe1159641a84e309ee13e448d8a9d0ce22e4c4ad80770aca23ba691c6e91a450996076822482a309940a884269b67049c4ad40078dca001a128c02100320a3c128807b03c208aa6d8c0ad055a237a4a6c95f09a625326d7c0ad01f915fe2bf89549a6325542618149151a0ad40268d30943700f401d86449197175440687b88f9702b450d46d78cca1b5c46545e5917a2ffa120c2410ef117162e286b70f961792613c9c912a9273e61389cf18392db60408b6c9b5b257c28d83e303ce32da314c0ad09da18a25fdc8411131206660e8bfb177a206264dcc9b12b536ae5cd8be59aba2a945f24d5392b60f346a94da988a20e8a6d3c2db084d2a364aa804d09862a326d2c95d05e22d22182cd450609316600a82db18111cbe411872e8ef70ee41d981cc8ecf1d9c3bd41c392aa070c62c81c094b3254404083cd051e29626d1c30f02fe36026d0c04d0b8d324e0b58023003e006c25a8d02836b247c2d9879e8363254c0da81b1116e165c6494ae985ca12541f08b5d0b0e0e8c5cc48a5917e229445144b392aa01345744063855a12cc1eb854100c5367e26484b51419367669883949b3732044ac875d1121366617082f69b2f1324462837f0cee0d7c4aa8363026e23fa64dc3cd022901b64de806c991b059c2c849dd906a292a2c6cbc717dd141e28389dd0b192b0e0b58ac2956f1abc3788c9a953f1acc63789449243204453345dd8bba25523e9c7270fa50c0e181897891171ca455b4825904a2a7a43dc95d05de113c4a4411792ea045a246c95b0716248220cc87b11162ef4646440f809a12ec1af43b588da12320cec40f083206721d6c95b00fa0ed41e383ac951b25540a48a8c9af32dcc5c347af8626))) (q (ReplayFast.packedGroup 6 0x3294449460b99462e7a20ccb31083118265988c8e8c072c3420c4601961a323a237cbd908dd179e5ec8bea882f105c5d7400b882e002a1bcc379175d17161bc8bb08b870de400545bd94261d522dcca130fb916de5098bac88db11b439d458f88da218a199c3330e7516161878ae88b031e1c4ac41b5836a257a2becadf12bd15c651f895a8acb27fc64f4561906e2a8228bcac312a914366d089548a0f35244a844ff921222d21afc31116350b061af895e82cb059416044fd9602254227bc79b12bd104e2e685c487b7324c4aa437d8a0e257a1bac01118b10d961fe837485d32b54236886306f225541be89c905d22d5c492836519222b043398413175a314c6178b6b06950ba617485ef17910ba656a846d10c60de44e183db05d2104a1edc2ad12be25541be8ad508da218c1bc89c306ca0ac4056816705220cf46358c5303da0a242ad8d85116618e44ae89d1098a0ff4174895d0562059c56381250a7a052466c437d92aa2b54236886306f20ab44af833d18d62d54501836506fa2b9451380ad1426104c6298ac7185e220c09289530c7222cc56a846d16aa280c5138a13175a361444d895d13a2132429e814907fa2b5c5038b6b0c550e5e3b7876d0c890df6657895286972b94513862a85d32dac4aa8ae5144e2f7a156c2ad07b62dac20b82ad05d22edc1cb895509ee22541be846d0db6270c27e834b15ca314c5138ac715aa2f7a156c39709ee20d44218841055a25544ae8abb056a05fc1ae8584855b13dc4218397108225540bf82ad144a2cca27bc4f709fe18e44aa832507b60aac2b980ad12a10f6e5f18b6b082e2edc17483db17de0d2c23689c289ff2dac20b84ff17c6143427f839712aa05fc15682ab0ae602bc599450d976e0ba41ed8bef069611b44e144ff92aa11b44e184ff16d62b2c5728a2715aa2f7a27fc671067a31ac27b88b3072e2dac20b895506ca104c258817f114602b43cc888308e2120c2ac85530e9e15f41af874712b6257408883cd0ac513de0cb8954872f25540cb84f716d6105c23689c306ca0cf463586db0c720e5c27b833d18d622cc31c86810db619c45b58ad512aa289c5ef8ae509fe1f9442186d50c02180c34b85e689ff18e425f439788262eb4258846f15c630bc3aa84bf0c722b545b5895507fa20d44ae8d8709fa2b945138125072e25642618d3110f62d54503862a89fb1f9457a44f795aa11b44e18b6b082e2ec45f1836507b62fbc147840f03c2104c60b8955067a31ac51380ad17be35b457284bf108622cc3408a2516650df65b5841706fa2ec41b28bb7081e11b43c584b0855b2f8c5b5841715ca0ab419983db13862fbc5d88a6b081d110622088fe89c721bc27144e797de0f6a271c58d07b513466b286fc897f22cc44c448587fa20ac22044738666218a209cbb108250216042869488272eb43a94397815a0a3c5d1839708262acc420884317fd104e6a9895b09ee04641c58412872f02b431c8ba30cca1b6c14783968827298c4a0439796be2e8c58b808712b60f34040852d05ca0e5c66f83df07fa20d46888b06872f247c3cf433d867a29d41bc800b072e2e8c5d7886f10f22f1c2368a02881f2edc35d8a38872f103c4a98397144e0cf453a8379195e2b941998a0306ca2ec443c8753175a2b54509440f867a29d41bc846d14060d945d888790ea62a0c5d643a985c21d2a1cbc33d14ea0de45f185b906ca11b4501433d867a25521b2c00b176221ba1afc83515010d2e5d88bc513bd0cf619e8b5516ae2724236886306f2002c4e18bb110de21e45e3875317462eb43398b6b195e2b54260433d88da218c1bc800b17c616e443789c317610ca627680d8855b02b417482ad0ae50ba65db800b10e621bc35d8ba3175d0b760108023003a24b4494878885971ca44d342c1828a1f8a154cd35117223544d184d0854f175c49689fe852f19344a94079802601e2039c07305ed00be017895084fb1bec60184be83670dfc2648955037626a459c419d92aa0aec0a68d3280e32aec3938c84805f00bc0d9895900e2067413e8955108a254c2f885f30ac20a5c6238071005e06cc4ac819d04fa25542f885f30ac20a5c341884512a618e4342802f036625644aa812712b6146409a8ba4852f17cc55d87d284fb17cc18c88db1461099e0f3824e836f103c4ac419d805e0fa40d989590ab601c40ce8001036e25520cec02f07d206cc4ac855b08b617c42f9856105ce2aec2db8a89033a214419481350d0906de187817b1b0106ce48d81b310121c042e187f1079e0a5c05781b712361c040d985c310121fc41e7878f12b60b041538d270be22d9c01782670ce2209454488f304fa0e5c3ed87df0b7a2d4c20942978f1e0b9c476427d8f1e256c28c82e707d228fc1d283c116c20bdc2768a9684cf13fc48d87010366170c40487f10f1e256c28c83cf05ce17c45b38561005e0fa4057808114a228fc1e082670262089448e80ed05d1099e17b84ed152d06de4a9802f03660fa43948071123617c42f988090e022aec2e1856100020b9c46281b703de19c4504851b0266297c4ad41b7833a2a24428879716f2256c1698ca7079a24443c087610b3906ce0178071123602bc4aa8683036606dc544870110120bfc2ce83cf0f2214ac34181b3036e2a2441f819d05fe1ca413388c5049a013413e895b0232) (q (ReplayFast.packedGroup 6 0x1ab2272c95909ca1dfc17a857e8927124c29383d10abd075616b86370b2e27f40ea864687ef19a41fb82d289ff2b5426044a7900e2e6a248c801161504860ff83cd0a561f3c169411f85a6126c090811e845b27a4552822c88b3182c3f3862a806b0dcc01a44098c7222c4508429f8a360a7c68c440589522e5c2d5440196d60ed21ffcc7f12b22fcc11e40458746011417b43bd80f20b4a1c1cc751912273a19fc51b0e350a7e28d8b6e848b31ac5a04211979e1afc5e641fb8046008439641f783ee07ec398420b84160844398423f8032006c396423d8cf21d44326407180e208e64af8671010d08b65b28a06839b256c0e6851111fe01f41de83aa84271ffc27f41f387f21f82038c1ed00e105a60b48ba083931b74454880e82f7188443e407180e208fc11e817b0392254a0bdcc2d12a101c6038817b185a25420bdc9530db618e453e817b195d0726456864e838f30cc4ac41b989520cfa0cec03b079a0b9447589cb178505ee109859f081101c60bd81b900e222ac4ae8823116a1c34610417b83722574038817b1b0a254a0bdc07103722574697816d145e230c411878d115622d460089591466256c4a8804f045a19bc2f88aaf19221fac3f487ff0fee0f6414f851901b607cc33b82b5038e11644c885d70112117c17b808318e21dec1d240db9252174c359819c80e3036c443807081b72564093807181b6254c0dc895d15ee256406d807112b606e44ae8951009e0fa467d89e702f6060c4a5417b92a6186c45b86db19f607fc18c86390c8a00f44f380ab1295036e0dc895d01b62544038895912b605ec1ff8401080905ee4ac81b912ba279c038895b12a2013c25385350a7632440ff82b5097605ac33b877d0a2e07241c1823909220f544c8407180e212ec4ac81b912ba036e41188c514821d8a038c95b0372257402789e7125201c4616895080e3254c36d88b70c36190c0d885e107160e240bd85a912ba311c038861b116e24a4332892f01b60be43878721126e2b4412287d70d1e208c42a45a98cca173435b87d681b72574623866501b5103609d80f8837306e4443840d03721fe457e87eb184608641ec89c30e22271c17a8cf2881b06e4443812712b106e653689530db6186c0d8840d0a0225444ad8a6d03721032280c63914be270a21bcb2f10d506e61f98d63096a254c30d86db036222dc3218665009e18e452f847f0e2228b41588cb1072a06e4351814d17b62dc416b440d94da254c30d86db036222dc3218665009e10342d488d313622d1c4ad895107e6358c4ac84c312a6186c36d81b1116e199415b8639094e098421b86e70cca20b441787111576174c0bf87eb0fd21f5c3fb82b110161ae434985c6886f248c4a986db0cca11fc4ac84c3145a20a41588749196210dc35186a50de214024d8c9530c361b6c0d888b70c7209844e189b10be224ca536cbe712b51cd66c9873494bf17c4392464f8db618e43274a41901218f44b78b5a947f2aec5204a31809e13243d240738eda01ca50fc81919851d865b987608fa31acc357422d904634bc116886a880b07fc653425b92ba1ca446287d104b61012509c5a718560b4a501ccb105f1279e3388a8a93c71aec5eb49df8b9a1a9a154cb25197618146c88b250552276e65d86788ca3307431540db9252036c39c85d30ca1270e4558711113126c6508889b059a14020c8c9e70f11062e0c8818b0c8123ee6d68892856f23ec15b49af8bfe06724d4c3d90fd11406163850093471f8448ec95b079a01dc48e498b97e6243a39dc2f50e751936639864c887723144f94437886e10ec1ca498599c6339418183bf076e360a4c0cc151861190e11f823d0c851936304864c92832304453889a926b077403249318eba2e32492c8c513010ebe4ad82e50a320eba48ec95b05ca14641d349058de21ba448249178112040c07f4911879e1fc23eac6fb0fa9117622e8bba921f1d7433c425584aa2e0a485c5390a6625a2484c3fd07c23332476cb6f1709236e0408a76892f254c24b89b091a3231467348b58c7a22620e5c3cf0fd501160e5804500c9224e2078ba3178d21e623f809a8c0331cc300486b85ae1c9c49a48678aa235ea431c817142d21460bf8a1e8e8331d43a04845808e245a41fc95d087e276c221427b828a134c69540ed81da09ea414c4c30ed91b9e45b89090ffe1b9a3d3c8c30f4d0a060568280904b0a1c4d78282833b1aac0ce86a88e631cc43ae8958900f216c609464d8cf219343f3cbbd1911016e02d805103751f9665c87a1197502a6045804d09da02a431347e38bde2cca3f0c35f05a50ea61b683a8805b061c01647df879229fa3eec7fd0c0d1f5e35586130d4d1f561f08bba88db11b45c48b6b07691b863708d188f4b36744aa479b85ce0cea3ccc6390f2f065c4aa478b806e24f232ec5990cb91e1e6188b830bce1e0612a86bc8edb255402682b103711d865c3897706651d5640387f70fe51d3e2eb87ba84bf172c12f474992aa0ac4259426184c2254a39dc5450f7506864af855b03411c9640487e88d7b2edc60946b185c21ad2216c42d138a10a2356cbc117ad1a164ae81490e9a35ca199c33317122dac62546838b6e30546138b5489c721a427144e78b861714437840f09cd19f64148b108ce71c944ae432788e60c9a326cca5173918ae6528b9e8c3f) (ReplayFast.packedGroup 6 0x17cc06f87650fd9054e25d87eb0fe202bc1ec8151063207f2090c5ef015e237a086c3d5075a04340db40cd832a064c066411f815605ac06d895d029234c425a83db151e256440482390a7a0fcc56b8cb481b7047c055802b009a054c06d895d02422f9c05541218986256c49d8121172a30842f989c281b719941098a2f1a5e1c2c26488bf11862d6419580db10061fa20a9c0ab023e12ec0b5804d005604845f380aa824322ac332821312b624ec4868713184624e43318c211006202c3d887b30f6a17cc57787d70e220cac4da86b311460b0c42a411f80562564055888717ce256a055c9530db6186c015863914fa06c410689530db602ac015861b036204843858b8f056a18e423f8297023e049c4ad84bb047207fc0268cfb063223340cd8c91157607f43f4412192a600ac36d861b036202ac08f812712b6048411c411f847225644438af714be07244ad895d0cda0fcc15b81a08157254c36d861b005618e453e81b1042619940e7804d041a12ec05588230cce1c2c4948437114a2aec2e987e902fe1b544018c6f0fad02ae0e7895d0986254c02686db0c72199423f861b00560a5c45b821302a6073c4ae84c312a6013436d86390cca11fc01588b70c36090c14b821305761ba43788c8b02f6254c36d8639039e013415d823912ba29f401e80ab07e6049c4ad8a010912199415b83cd023d05ee2e38cb10c26197c351817b0405054e0bf82b10eda054c40187f70fe1083631c866508fe270c2f88ad1155e020c14789f0840725ac2a487f70fe107f61ec88090bbd073e4a986db08fe00ac30d823903622564280817f0ab60ac453741c992de0b5a0cdc04d097605fc33e4183837e15ac0a682bb13e9054e4a985c7072a054c32f8655029a1a8c35789f5124e1aca0bdc915168502ae0268183063602aa090c95d104e04820a9c9530b32258a090ccfb03fe01ca08fc081097a08344a54085998631841c1407392ba0fec6d282d280e307fc542402b805601c403980710c7a021457e85e506562bbc17a8cf30da626a2042c02b17ce256a039c95d02f62f9c4ad40718336054c65c8a2702421d6c0398ad50b1e00ac4e48b6b16e62e1c2e280710cca0adc6c986bb1ace31ac19e8cf71b3e02143ae804d1a622edc20782b108fe1e940a68b710bca32044488ccf0c0a227408f804d195e2f844168abb1956072208fcb57076a30542888bc1172219e466d81cf0bde1c34572811f0fde30e44f741cf809a1fa4655880d0391066e4ae8071142222a450688c3117e208c66a8d8912b224a4333802b009a073c255803b079a045416a82df05b223fc148819b0bd601dc53941cf92b61c343f48cab0dae0ac440689ad1322118c17a874e839333cc1778c3c810b01c450681c9121a00ac01d866512b220241fa87f5117a2a645d989fb17fe0f3c30a82910d9602120a9cbe7005504860158be712b5045623f8b9680e7059c015c07112a618e445681cf00e204540a98953115a18e41308115009a130c09082b10ad607745e982eb0c361b6c50d847f005608e41e683f900e601c44a988ad0c72202444c8a5f0e2217cc3f44073840609ec3f0807300ee1eac1b682ef13ee03941b0415392b6054a0e7c95d1421048608a807112a61b6c456861b0c72286c23f82390242256c0a9c953039e072457e890d009a1b6c31c847f115a186c121826111362f8416387110be6054c36b87e919561bc423188030a9233cc2ff86b3122a1edc444873a839f1d142f2412184de05f40bc84d6822b01c44a98639115a256444c8745105a2ffa038c2390ab60454038895d176a0fcc24e88bb0626048208ac07112ba04542ad8953195e11fc0e78145056212ca0e7c3f308b6254c456812712b60fe45da82d30562073a08ac55b12b205fc4a9861b0db601c44ae84b50c7222b41308243022a297c332863910120fd40e487f5117a2ffc2f98b710c1e35ac0a688c1119219644b58915133104564ad81fd079a0e2408a41fd80e225744ad81fd12a618e400983cd08fe288c5da83f7010208741ef41fd92b6199415b83f3176a32a20e7c953024e256c1e6804d061e186c36d8a1b04c235d46458cb309da0dcc49a41c38f9a0a5208fc95b1972330c22b407180e20c3c25d811f02d600ec24e804d0cce073c14e86df0386256c28b8c6d0e1a23fc3f487eb101a0f3c25e806b056230ea0e7c071023e073c0fe803b061e0f343d641fd82f6256a0e7c9e712be01c408f8667009a12740b5830f09761bbc23f81cf176a0c3c54d82d90241073e4ad851718da1c3465582b11879070e36d829d079a33e403e875682f72bf455541218ab6315a08fc07112a6049c4ad861b0db60c3c456863914362a52038c9591012149c4a9803b07da256c08f882300e224a41ed88c5090e25ec2da8387110205ea038c959101201c42a6411f87da256c293895302d62564394880913ce257c49484970a76254c5da803b02d6256439482b503fe04840a181fd0386005c08f81cf0c32121c29a897a8a772314411847d11a21ce438f8241009e16a417c4535870e16d224bc9590e52202403888c50ef10fb64ac83ed17fe149c4ac895302d6202429a8497090e25ec54c860d070e214a29ac95900e22342293caf712b1145e38683f4840307dc18141f592b60f3426981f480131bc4004416584020592288cbb70d76))))) (q (q (q (ReplayFast.packedGroup 6 0x334450281050206264408f80f712b2040c082811f021201344ae895b08be13c427785390a66018424582ef08720bc40ea886681ef0bfc02682ef08720bc461e80f703a90bfe5a6806100d204741c68393011d07560dd8a6305fa075216bc0290c7212fc42188b30d022aec1fa42a185ae282c39e820307da1192125c9771af1015e01b8057139907464ad807d04960e920c1c20308c905764c2800303a1045604983a481ab22cc4ae86db0df611ec06a402992be220c01440d592ba12d408f82f7170a24b400284750b52280a014c0290bde20343f440298c72256c4af851900520f3417280d500fa040c1d2811501262564026815b9b0e18b206ac95b0052361431c895f1aa60e2c08a895901aa12ac50840d592b600ac1e6851901aa2a8c1c7812b0b1504564048d370fd103fe01b83730675035617283f107de162c56640298c72256c4af851912ba354c1c48029029214f415a83cd05ca035403e810301120e946c380ff108a092a06ac02b08fe256c17283cd12be14640518105006e2622051c95d07c61bec2c3874d09561312014cd530c72359c67b895b12be146436d8d87022a01341a181150db6361c4ad895f0c72146445989d1005201f4081809b022e0f644ba87e901aa00f4322861115760a8433083c1066a0e92014c115009a2574261802b1b0e354c4af83e312b6146417f83d1078e0f3c1cd89751532026c4d98107020a175c071811f0df6161c496890b085205740ad80a30306166c01484d285ff22cc08a86db1b0e256c4af895d07c618e428c82ff06590d0e0ce83cd05ca2d54560834300fa040c24443438056257c4ae83e312b60e2c1e682e508b6067463585190686320465d82e90eba22443028ae508e62d5419985c5081e00ac4ad82e512be333c4ae83e30b7e351c28c8d35023e1bec2c384e90a6614e421684a1094a12ac09a813b0486192c04d830307aa227459388d503b21cd45be8679182a1012244c4890749116e026895d09860dcc01b8a53020a019419d858b0136075c252814507ae0f541a98be8880b14445c8432d809a0b941968373006e0414032809b13fa0f64202432d92ba130c015811f0b0e24b419683211892116a202c76f0fe10bfe31c802b0db6361c4ad895f12ba125c54c41159b0e256c4af8d530a32256440487e9079a0b9408a807d02060e9458c83c109a60a5417f849a822b00ac4ad82e512be0f346c3895d07c6146408a84ab0b0e00dc0828988822b04541748c6b15ca11cc513895b15aa12442e2840f079a31fc01586db1b0e333c6a3895d0c72359c67b8cbb16d613043418511077a2e443028405006e04144c4440592be0f8c2df895b0a3232ec69a84050df610b409a82430606227446a88d904261194101873d1abe2e9c58e89a50cf21c6c396449b8e462aea08ac95f12b625641e68a990c7200ac36d8d8712ba0f8c24b807d022a040c06a8397067235f224bc3e30a320b943b78b07089e114437d84ed006e26221a1c34314a604141aa809a868725741f1811f0df6161c2998539160e1284252803d0276026c1aa834f0685124e57f86cd19ea18b2248c33312ee037a245c11f009a257404d89b31202018407182ef0872168c17b4489812618b21fdc8d90cf20fea030c95d0df60d84221813f05ee0184558445b809a00ac3f8845b0ede0bd45838da90699116e01587f10f721dbc2eb8b0708b61bea23dc599160d117e1f18519198e03da22dc105008218b222bc6fb160d11564a986330c2e194c14b443785d6302a1fdc213134a0fec2324327934a0c9a1fdc98d04050fde5d4821c87db14741edc8e305d616fc6a243bf9a720b5a1decc7f12b222443a88602875b067c17c41d199c633944bc83bf076e07421c3c723142d0d7e3468b2285870b1c66b88d505860c9e46c8b1d04722e9c2328d5f0e7a087218dc4b911c10c6625c8d5085d72b1447042d7958a3542167ccdd19e10b1e66d88c68587336c67842bf8b8621ca15bc86910e509ee2e1886e8017002c437426190d221ba11ccd9111cd08766c884ca8427364c473420d9b262182101cd93099507f63f482bf0fd5073e041845e839b0b3c69141c98fa60b5a0c1c677030506c61f489088343236c4ad419f8cba254a01fc3e1007d066e2a98492805b0c6c0164195831e16f20c9c00d06bd06464c583fe831f11b42db417b92be19c448f879e815702ac222405b80b60414547826f1079011601d8451089e0444022417791661b6c248416d92ba07b423d416b820a010407c415392b223144f987a90ef1052e03a86fc828703941de411f92ba130c0c8410d8672262207bcd03031e16aa06fc327170d036e4ae8455098619cc09f80f0819b23444ac40ab925a052c4a440478cca1f42015c0db015600ac15a804701b60ad4055802b02d6037c055816b01b60ad4015811f13ce257c0ff814319fa17740bb8cfb0a1a0c64653849b09a603dc17b84ed00fa03343858a5f0c75033609087eb097605ac3fc83cf019a122c2aa854f021a07320a1c11f00561c2c4ac8a5f0c75037e4ad87f9110e32444ac804d0bba33ec0a940478472011c698804d12ba28bc697870b036605b41958b59028632443f482fd07b22644044858b1b2d011e15a89591012221c52f8c0112b6067c4ae81ff099205243d28a31008e0fec27280df0c7a18fc0e440df9386) (q (ReplayFast.packedGroup 6 0x2504404866508fe2574261800902de013404d89b3020a175c08f86fb125a1ee43de82f50eea1f14221889b029a1a944588c6f156d00f64a9863912b200f469b83f4807b00244ac895307ea297c54c85f30ffa015c4ac8009110e0ba463583f50be6297c67b803d197200ac4ae816f0b7e351c572847316aa0ccc2e28a2715aa063c3a98c7f1ace1d6c69a851116120ef45c8860500a622e446a88d904261194101873d1abe2e9c58e8ccf1349015e0048b09001200ac4ae816f10122ecc31c851b03f2257429e850904e2337c05189c5053d014e33c833f0e5900f6004802b12ba05bc4ac89530c72250436d851907ea1fd454c87fb0f421e8c4048665153e1a54040871b026a17d4532402d803e008465a402991fe27e417b4009832e00242f78b32801300a4338895b0056002401e892b005a256402981b1061e12541d4804d12b60b941e68b5d154613b403e847f0911014e014803d0ce218e441a871514521dc401788f711e61b5c2a487e8805b256c338892b05ca0f344048d3f046606c424a802d085e2d7437f805d154601f41d28377059500f64ad800905ca0f34014867112ba361c158803d036205fc0cd805b00ae014c4ad80290ce220245b380d50152140a06ac0290012257401e8b671012256c17283cd056205fc02d8057015220244ae803d096a00ac24a80290ce206c46c3895b05ca0f340bd891f0225014e4ac848f00a502a634b835880b700ac01e8495005219c40d882b11b0e25744ad82e5079a33b42178b5d089e13b402d895d005219c401e81b1092a05fc25a80f680b725642c280fb00fa045201ec95d005219c401e83fd07c61e7c48f403d807a0ac46c3895d12b6002417283cd005219c402d88df01aa2574261887b003602a206ac11f0df6150c3a384a1094a014a02dc95b12b2016c28c80d480b725640148639007a00ac4ad82e5079a016c06a405391be2574261804d023e1bec49685370a82014c4a440d58052297c5b3835902f5016e4ae81490562361c4ad81f90a7a074452f8b6701460d644e0805a807b18e4158802b1b0e25744ad800905ca00a433886db123e33b40cf8175033a013426181d515ca11cc004895b005600a44ae819f02ea06745aa83330b8a103c560875d009a33b448f8d670562361c1568c6b04de09e406a83cb1902224466781c119a621044218abb02ba12ac67b81c5020a1d7431c8d6712ba0b9436d810b02061bec2168b07026a00f4121830305522e442888c15128627a4503822d0d460bbc35883bb09aa259a0aecccf15ca11cc2e2840f0eba0134015895d033e33b41588d8705ca10bc5ae844b089e13b443c80fb07b20f5c2eb8cf7055e216c60a851117220aa45798ae702ba0e8c68a41d58b5202fc0ea895d0562256c1fc8bd303a507566698a211082210c47b88f3157624cc378856b03aa113c27681c483ab10b43a38135095632c432582430d261a8c17c8803055d074e0c9895b09a6268a0e2c87907b21fa20e0c1790326256c1fc84d3123a298a0cfc3fd07c6293a0bac0290c72256406a8175095624fc5fd884319d505d601489590c72257407b89c11082210c67540f7805625744ad82e5005233b4217844f16ba13b4404891f1b0e0f3433881750e6e161c1d283c102262f5407b87c08227256c4ae85870e6e0e941e083a7022605142778cc10f8105d61588d87000601040b5815b0e3a175c4b687d6822710bc2278b5d09da256c39b8587074a0e9c0498afb09a50356014895b02fa05e46a9891f09a6334c055ca5f16ce0d62054c0a908b5018e275811e801300a400488b3062e19c431c88350e2a2294451802f11861b5c0fe85d880c3175c5ba405593ca0eb2016c5f1038100260048061097600a433881b112b6257401682b5029211fc0bf819b00c631e406a80fd03ae01541ec83d50bae25cc05540d591be21ec4ae804d023e1bec17b892d0a6e25240e9805385ea1032016c95d0012013403084bb005219c436d891f02fe361c15885a9005a040c037862d19a20f642eb86d302ea1b343528583038a22cc0cf402d80c200a44ad802b001200b4030802b0052256c0298008805b33b433881b10c720ac46c3817f123e257402684bb0ce21b6c3b68a010b8e03540ee8055022600b414b85d709a60d7c3eb405399da19c40d882b11b0e05fc4ae804d09761d243b6814d01aa014c2498cd081ab18e44ae82f7100a0b8c06a4009805225645a986db00120ad44ac88091766256c1e681d50032007c010830100fa040c48b8c4109fa013c1ae803d11661b4c322826b0c22157467587230efd0756014895900c220245d98009056a256c52f8b6712ba12d40a4805b12ba12d433881b10df60d6434241c1805e15f207bc72319d503ae24a8746801300a40048671123e1e7c4ac8b6714be0d62004c02912b216743fb806101d600bc4ae80f7116612d42f885f310120c5c15886d302ea1b34338891f12ae256436d800915262304023814d038236340cf89e50b1103de0bf806081d725641fa40618052361431c88b31b0e257425f84c50d020ff44218abb056201840a480f7009a237c6688a05151a21ec0dd815101d503de31c88b3005212fc421868115760fd44ac40eb94c603ac178894880c318e44598029097e210c3408abb05620ff46c2895d098a00ac36d8d8712b633b416b8959009a) (ReplayFast.packedGroup 6 0x1741d887cd0742037c085841315aa08b4633405d879a01dc03e858b07de017207dc0f701b606042ad8a1081ef002415880ad0aed037e158809b01f60f6462a40db8116016c00480ad05620a3c2b785770aa2155c06d808b00120ac4056828f0ade016c0c085770aa2155c441897101aa037c07b40db8226146c4ae83e30e3615442ab828f00d602b440487f116be03dc3fe809b19be041c06d810f1a31044e06f80f6821f128448540f792ba0f8c14780ad12ea337c5af811f09d20b445318c8701ca15ea06fc95d07c6130c035804d056202b404d8cf300de043c082810701b60bc4177890b14c632cc1b884a1060d03564a988ad0c3620243f88a0d12821fec4648775052a118c37285790c95022e00482b1015a03dc00480ad00b62564045855b10121fc43fe826d19be25c44a9818112821fec3fa83f50aa2155c06a895d01be1b945af868b022625644a087fb141a3354464896b08c62454423887482270f8c28d86fb053e10b425584a1043e226c21988c90bb604ea07bc28f0add037e004897112a6016c045855b12b220241fa80d512ba02b43f887fd04da337c0c087fb0fea2d7c07188bd14fa037c10a8b2081bf254c30d890d141a335445e8a7d13f620bc06f40e387c6146c37d829f085a12ac09a821f1436033a06fc2470d2903564ac8729050a054a054c72910121f0a045c009015a0ac42bb406b815a0f54084809a80cb0ecc1dc896880c31f043dd83d900c1016e4ad8009056202b46a983890716298c147856e80af2e0415c83fa80ab34d4150404791aa0c9a015c69f0d421ee2004c02b0012049c4ac8a5f07ea17cc4418abe807b1bc44a2402b805620342f787e8805700ac01e8db11b0e00ac01e8047009a040c0ad809b00d6045a023c03d0056040c00489531b0e026c1ec8055007a00244a9802b0206361c04d83d918462d54026815b07aa0f5c03585d7162e257402b816f0cca361c31c89410fea2a6421987fb153e33bc14582930d5e1aac4b98870808334d44ae8d470b7e10da01ec959005620245d98124806b1464670402b80122c5c015803d00120104023805b00ca00d4318819d197205a43ae803b09520ba46358cf7199e01342d382b50eb634d4045816900760134404892515322ecc5ff87fd0002284c1aa81b8811732044488605113a235405483d91322022c2c582d300020d9c16d813d183206cc2dd40a995ca11cc4e48a2700122b5406f85c519ee333c5c98d670eb600ac69a8b6b1a6213046a28c1511b21d4c109846504061cf46af8ba7163a269433c8b9113c601545ab834a80cb00ac004803d0082011c02d804d056a1c244438c2318420f642f985f1015e29845ac8abb01fa2e3c33a84a9099206cc182813d05ee31c465f89d880b7256406688090e52231449281c70482016c1fa8a9914be2ffc2f981530ff6228420882c90b4a0af432b404795aa2b94239803d1392289c06f85c5081e00240208065009a011c17480d519021d74448802b033a32e430280350c6231ac67b80a91a8a2e4c6b3875b1a6a2dac2608c150a222e4433c88b911aa2364109846504061cf46af8ba7163a333c4d2404792522bf433287091846308419583d91006202c0578a611576284444b88a50c4622bc26486b3135e011a06ac0410012202402a819680cb24a4004895910121ca449281c70f86016c254803b119e0192054c009007a00ac0b780a9095200d414f40a9808224a401e800912b220243948925038e1f0c02d84a90076233c032ca9917fe1ff43cd856080b71c2451f4041832e00ac020803d001225740b78035023e014c26f84db09ba05b2029c4a90dc101064ac880900122ecc015895d02de00f415884a915321ff4020802b0952063466f829e8083014c020829e80a712a40c584410c8100f601e895300a6019402d82b5009a0f644c8808b0012175c31c8575047602a45308abb1b16000453140a99ae2229c204880b10061acc49486650c7224cc36b89050a92118c3db87bb10ae21744f9406592a6014c00480558fd217c42ba805480bb1464551405b80a600f402689530012199457e89290aea11fc2048d71114e01541ec8803101626cc35985d70d4e1aac0e689050a92118c3db885f10b227ca02ac7e90fe217cc5308abb03921c9c3c7866080a700f4004895d02de130c0298b49133634940a4853d0e9a0bdc2768961089a016c1ec887880a700f44ae8009005605bc23f805307b2026c08281070212047c2998539164e0a7a029c03d00a6015423f8b5500ad016e15a804d18460d2401b806503ae016c1eb83d506a625a41e9893c80b703f45d940578eba3204174889118d633dc667800915fa2b9423983330b8a103c015895d0b7e351c5138d670eb634d43f487f115aa17cc3fe818f161214445c88c63113a235446c821308ca080c39e8d5f174e2c744d286791972196c1fc866105ea33cc0c983e702862b6202ac47f12ba130c004816f009a308c1ec809b1366041408585d701c6047c209892d0cca25744a986390db622cc0bb889b00aa202c22a87bb05ea33ca02ac2af0f7a015422a81bb059a1a92029c953007a257426186650c7211fc004816f1012250402983d707aa25d41a7835b06aa221c3fa8a99127a1fec01b8a9f023e1bec2998443029a04fc3578ab705ee0aec15383a901f6041c59340538c72))) (q (ReplayFast.packedGroup 6 0x13c5b580851ace12d444a8495072a109c0a681350d521a241cb4085999e2d544a982c3008e0212054cc6b0152359c075844f08a213b42b1402b92be247c27b884310822894572895306b20dec10a8219162e32ec1ff895f011623dc479891f0e6634d4335895b0a5e13dc1e78ad512b2202406a895d0b7e351c66782e5021631ac0548d67111a03ac24a844f08a2109c09a8645053a141c015410b98fe25645aa89530fee1d9c44788c91ace2dac2fc80850585011e667894313d2296c3c98046815331fc66780a881f72b94513819481ef0ac45e940e796aa11b2023c679008d036e0038b17000e257c06d882b12b6060406f40e3800e257c156875d190222443028d3519ee333c6358a7500122f8c0518ae5144e0ccc2e2840f17de2e4433c82c3198627bc6278ad5031d037e4af866b123e14bc04580d512ba0b941e680ad051e02043488b2b00b20f7c22b40db800e257c27b891e81ab257c41a840a815331cc1ff8c89058e0b0c46a8cc311b2307411c823f03ee119418183f6814728945994047913a011a045cb1512bd01e610e846480ef144c2af407393122be45484071815a1642030c24b08d901566b3873c8057337c17b4007801225c44a98007101a00ac2ba8d0d144a1fa2022c17f03022842020c5ed0fd100ae0048007101a257402a8071184600ac0b2803b0952010436782ab00120184003805500560a440b3895d07c615442ab84c30d9e0a8c5968073007601143ef897280e701e44968445035628ea020c0af01621be43f6858b05b6178a015c0ad0012018401589bb051e1642015c06100aa064c4ae83e30aa2155c261817904da09dc015874d00e6044403a843280570024003805512ba01c4030855b101a308c0bc8077197209dc13681810b1e2d5423685c50b8200ac635833d0eb616fc1f184c3199e2f8c2078bef0c06181444e808b05ba01046278b5f140e100460a408b80e21d6c6678009000e01544ae80610ab62034611817900ee32e4635833d17c6163c5aa846d0b8a103c5f786030c0a22740c085c10056022a020cc6b0eb633dc6b38d47199e19344d28b1d09322364020821301aa11944f78c250405022e4a98c5d0f0a163c5aa846d0b8a103c5f7880d184631ac2e0875b19ee359c66787e90bda261c69a88d500822c744d2864d189e30545b583b480ef064c28c83cd05ca07cc269807715fe0ec43e68c5c80f3175446589f505ea053441f4071815a01e402a892d00e201842a88557000e28ac051826912b625741f184c3011605142228111107a20cc01b811e8147002403089bb051e0a1a045c95b07f2074a03cc00900aa018403882a3000e317446582f512b625741f185510aae130c1fc83cd03a6051421e883f09d225cc1db83ae80e325740e0805480c307b405680091491017622589aa80ab001c02a8959118a18bc2fd872480af2d441ac405580120ac40568061001225c44a980550ab62564003805b00ae0fd42f68181130e02b440b87f10ffa09b466f895d07c617dc2098b090bfa35a46358cf71ace017427084e916be038c14f871b0d1612ac4e282f7098a028c56b868718ed017669a800912e22d5453a846d0b8a0cf43ad80070baa25740568959102e31fc6678be311f62fbc1de8b9100ba32e4302889d11aa010458e89a50cf204945c04061851e15ba02ec7950a322bfc3de405780120ac40568057051e15ba02dc5e90e49015e4ad8055015a001c0bc817d04da07d4040807901ce10ca02ac009056202b42bb402b96a22c22003c009056202b4003828f0add001e004897112a602a445688a70956022c02b8db101ee036c02d88fd1252156c0c0805d02fa05e46b3804d16aa0ac40568ae517c603ec030808b0eba00244b8895301b603dc2ad818100ba31ac19e80ad0562016c02680570152229c07d8c81112222b42558db1125205f40bc85510aae2d545138be3000e1e146408d3511fa31ac67b8d670eb6333c5728473066617143d887f115aa196c0c786050ea622745f788d5172219e44d28b1d00aa34e45388cd7198627bc5b584ac800f05ac07c810b020e001c1ec8151021d001e3e489290fe21ee40158699000d018603080df021604142098ad500e20f640a8858b0fc20fbc16d836702260bca038cd3519ee1d6c667875d18d60cf4640889108e60ccc2e28a27031e1d4c5f78b9118c6227446a822d0fe21ff45b584ad18e627bc22c89a5163a015469c8a7119ae330c65c807103fe14642c583ef0e05044e2708b5c821f162c3f083ef05b60d9c3a58b5d0a1e0dba07dc92910121ca4380888b0fe203e401587c90d32042c003c7a70a8e15e400340a981ee036c2ad8181142101764598ce880af00244b88b55144e2b945f18057189e2b540c74057801225c44a980fb115a34d407b8cf700b61d6c667808b0eba2f8c572847316aa0ccc27385c5081e2fbc4598c6b0c060604255805d00122f8c572847312e22d5419984e70b8a103c5f786031a6a03dc06d805b11fa24a467b855b1ace1d6c667808b009a0ac40568a2710121ca4462870101521fc456a816b01f231a432d818f02061814627889d18e623543048057053e351202ecc811722318c44e88d5176e036c47e89290d7605f40bc855b1ace02b45138c7313de11644d28b1d00aa34e45388cd71986331465c8769079a134c28c82e51736) (q (ReplayFast.packedGroup 6 0x13b2021c105008507f666b8cb912b633dc0e382cf11aa2c740148ba714e2238c6718ce515e607543ec81fd08c9010e01b8373008509de0e68c0f04ed05060a0878884ef0574120427190121fe43f8406b92be156c1478cc903da01ac13f426f8eb62b6a136c4ed013509365128c96838331fc5f981c0841707ec105824d094d09ae1268b9a84d32e0c5f282548017105c005420d82ce0832121c19113da071c6078cd7059e1334121425b986a0d8a12ac981037f095435e85e68097012c0df424d83f608fc4cf424b83da2d2a004ccb900fa335c1678009005108664d2815d0eb60862014cb1d0051002665c8008848f26941204029893200a20e0cc7f12b207040e2875113d908ce63f8959182208ca0c7c58f02ee17140d98977031d08ee17583bf047508464d28cd7163a29c4108424191aa2c74104423b83aa07cc101846480f309041df8d4507b616fc03c41f584b609320c1c651039e060c46a8cbb11b21d6c0fa4029805208ea121ca71093209065fe88e303a6119410e81f315d6015211ec741143d08ee69a8238836b1d6c0da4209974e0bac03c4009847608240044239877e0f6c0ea823908c907f615c81fc80fb31fc03e407983a607cc03c423b9972256c53886e3001331fc00489588473080c0f980550b7e35144f04211974e27846ad88e300aa0842119c6510ea206c20c1c651181e07340ae8182843f303c3a88a1e843332ec607421385de0582108c1d703a21192106c18119aa254a0e6cccf0399060e46a8b1d030508065d381f280532ff447181d508ca080c01481f283eb26940ea8b1d040211920c1cba705d607d40f9818284032e9c0fec1f3040503de4aa817901ed01862c7806112a907e64aa84730ec101566b0805483eb357c10641f39abe01520eecd391061076e63a860883af359c3b941d59ace084a0e9cd67047107466b38742839f318c16341cd8c3e0b1a0e3c605058d0716631889c8383187c44e41b998c622e20dac61f1171063e0c78752836730543a941b1903218aa0d5c8191989067e60e8cc4805b00b44af419d89620ef20cdcbef09c60ef20cac8090fd105be0b78b1c831b147c0f383e3196d04f625783850279062e24a852b10a106161f1811e82f70b8421841778922255201fc17f007d00f640a803c82db257c0b6879e82eb257c415879e82df0c0c4d2416d941e159a0b5c9c912a505965388d1b02c905a641788b482cb207c30e415d986e0b3a0adc6bf0d8103d652a80f481bf2e8c5aa8bb70b72254c6d5873e812f04cc28d809701be30120a4c57908c505165938bba8287205c1c3413d889612840ed411792b20bc4186834c822b247c62e4113892a1f52087cd0712b101be4ac804d19e601bc641410b97462d542368bab12a606542408b8314aa2e8c3c38b8301eb274c11640e3847e080201cc167051a04cc254803901c503ae1468c8c81b7156c06d40e798fa1ee2071c28d0266146c0f683ef1812025c06fcd9902621d7c21640db87d2368a06ac43f13aa10f2068c5d3039d02fe1ab835501e902a66408b9080a70f8c0f6851b02660a34029408b83d626f441d8da680a7025c029408798fe25645f78b91047a19e45c1821114b502165eb878108dd01f61c18cc280d70e241c58184805b0d640da402b9a760c62014c5bf0dd500265388d1315e6206c40e40078012001c06a4009800e2c5c016895b00d6001c4af866b0012247c0ce802b1082210c014801f004201f451088f3010a0c044ad8c5d119628946c783c1082a1d541c887da810b02b4158804d09da045c0374029800e257c01583fd00d600244ad866b010e247c4ae8291005214bc40280ad16ed00a6261801b004601340b382b1005100ae003802a805b01ac004895b12ba130c003895f0cd60a440b38087123e00ac40483fd015a14bc158804d16ee00b40148023100901ae035800701a901ae0038b1712b22574003895f12b62024488866b00560ff40438009052200ec25482e507ea247c0578a7f01a214bc62d4009800e00241fe802a80bb0dcc5cc404790563352015c95f123e13da004c02b0012036c535402b800e257c48f84f7108621043358b1712b614bc0458733005603544ae82e5008e359c051806b00b9011e0038b17197600ac4af80a9010a31ac003895f12a62c5c4ad82e500560ab448f84f7108621043998d350cd614bc65d808b176e03544ae85bf1a8e33dc6678b5514ea00245f1880901ce2dec1fa8ad50b8a2b94035840f144e063c02e8bef189e359c3018c730c9a037c302860905860dec0238cc316d6092463087ef055e16ba054c085123e13dc42188410e6603544ae85bf1a8e2d540714085800e257c58b895b05ca0f3448f87330cd614bc06a895d0056130c06d80ad0562013405f828f01022d7c64c84d080bb02b44ad83cd000e257c6d1858501d6156403e852100ba141a015c0db001202b401582ab0ae500ae003895f123e256440487e900122f8c67b80ad0b3a2edc5aa8a7515aa11b42e2840f17de139c1de8b171976181427b8843108228945138ae5031e313c015824901aa351c4ae85bf0e6634d4158895b01160f3c06d80a912be2c5c4ad82e5123e25644048b5514ea11b42e2840f17de31fc0c78c4f17e632ec1ff84e7077a181404588f711e61ccc69a866b0a5e13dc5db80d512ba16fc6a38ccf0216) (ReplayFast.packedGroup 6 0x33dc5aa895d07ce1bec26182ef00de043c08b86b507b2162c4de8c2312ea01d42bd819b18d60bcc56a80e5008e03ec05b8d3517ae0e645c882ca830b016c01f8951015a06144ac8d5d016a00844e48953154a2dfc5be80950a8a077c0ec822d0b9a021c1ec809b0212200c405804d03da066c1588a3712860e8c03b806f12ba06a44ac84c706c20bd452241a992d20c244ca8a10830b27244a98aa516fe2df404a8545016a00846ae8809132e021e2b687bf0f7a257417a892d0df606a202dc9c912a602d4010822d12a22df45bf865f154a025451b8d5d101a172c0c2895900b6151412f894f00ca1fd431282f5125a1fec4ae85ad0df606a44af405b807e35745bf8b7d012a27244a98aa512a202d4010822d030a256402d8c7f0b96203431881fb128625e46678cf716d60afc5d1841716aa256c65d80810a5a0b8c02089b9079a2f8c528857100c20ed4271813902ae16c431287bd178e2244391895d1a8e24b41bd86c9130e0ff41f18d35131e091c635808683530f8c36441858b9600840c285cb101a151431287bd12ba24b408f83e3035106160c2895b0a5a02044af880d022a15c4488418592b614b4040880d00420f342b886250f7a257449681848353257c48f40b592a2281c14780ad16bd01164a8828f116636143fc8a11008a02d4158819b0ade27744af41a5834a06a4221426d92be07bc38c891e84a712ac5c541b9913209f425588ad05c22eea0dbc95d098621ea0cdc639064a01c209bc95f106a10ea096c7f90fe102ae24a8d18811b247c0464071851e01c2046c5b30acd00fe01f888312a100fe04680ab12b225443e582c1007e2572055c08d12be25443e580ab149d02360bf89c912a62a945bf8b7d012a077c6ae855b0aa615642418471011a257c2ce83cf07ea2544056828f123e0a144ad85630562141c09d8c4d0a4a05b44768c9c805b20244af89210082050c016408d92a202341ec89590ab6257c2ac855302fe27244a98aa5057e2dfc5be809503b2077c4a1828f015a0ac4026874907aa247c0a68969025a256c04082530d460abc3de8ca104ae1aa462687e8825b01342a287bd0d4502362438959036e0bd42ad895f08fa121c4a18951025a0bd44af89c912a620d4525891b165214c40468021026e08b462489b6825b25741f382ef05e21be448f88cb04d9023615f828f1392254c503885b011a363a006c00d002a2cea004c9510012220c4aa4101815e17bc524400992b200241e7806590121fc2004c169014225444ac80ad03da0a3c404800900b601044aa8711145a1642004c951000e2e8c032895915aa163c1bc8d6918d61d6c0b480a1015a2f8c0f6828f19ee2b9451382b919be05dc5e3819b17de04044a18cff1972333c65689550b221b640968181008a2d5408580471a8e0ffc5b589070011040639682f712aa31fc4ac80651ad231ac0b48be312a2001c5d18ad50b1e0de45728a2702ee2f1c5f78b9103361d6c05080ad03da0a3c67b85910db206045318a2d008a254c0858a0d008e0ff44ae8d4713da2dac17686510afe06e406f8b41035609bc0148a71199e335a050c955115a25444b8895280cb25544a880ad12b625441e68007051e33fc04081ed0a3e05a44ac850b00ca06540d040658aa2155c4ad8951079a001c1478cff010207b41138b370a3e0e2427484f30dda296421982c512a6134c08082df1a8202841d2895d15ae12bc03241958756016404c8a5c82d325444ac8301032a202423f8169051e256c0408d2d058505a60b48899105a2aec3f441958da60652180c95112b2255445e8bff0e8a065a0b5cba302d50be61d18a56845300ec489822881eb260407a40cb819604c4216422192be247c66940ed978e066a025c007051e020468e891f009603b40648531148503b60038081051e07bc0258d1d123e05d2025c007051e020448f81310a5a2db406280ed014a07bc17c81eb0a5a25541fe88351a8625744de8a630986012a052c0bd014a088217fc5f10be60d6448f8cd285f333fc38c42bf800e2542062c0c5057d03c64a8895d019211440988075044a20ec07842f398d61d7419e889085d326f455382d282d703d40b5808485af0a3c4a9822903310b3e33c8246859b07846b6408797de31fc5c880870cf22bb44c042cb997208fa164c4a912a2059c51d80ad026625741648bf7090a049447f42c9895225440038167147602b4099828f12ba29ec47f8a7915f10b1e03a8058858b296402c89bd16c60bda161c911019d0afe06e8220857b07a45e840f597462f5c07a8084857711b44b28007174509ee15f827b0d762e8c1bc42b980f6040c06942658a3613e2065c0cb04c903c605e80f082b3057c0d381588553304415442ad83222ef433c42a98eba1942123ccad048d0a963fe859c85270a941624277982207de3ae8c0e82df2e444ae85bf1a8e27b40b781f7048105be5c88cbb12ba16fc6a3819102dd08fe6568679052505be4f681c704ee235411f816f04110a9e62f895e82b305644b44007800e2552151ccdf14fe043a108c8d504210a8608c82db12310a76656864d052723544d28292852f2354149cb1d041325746a385bf041109de33c8276848319440e6821904810126024800e852334dc1fa407787a612942a88076851b001c4aa428b81fe3462142c809133105ee254810502f6)))) (q (q (ReplayFast.packedGroup 6 0x98c2c58075160a10cc017895106a60f5c0728161190e04ec27d845c805f2dd42eb891f01f60ff41f184f518d2257452489ad156a00bc17a87eb0f221eea07dc021003a039c14f8bbb12ba051c41a89ad112d026e056828f09da026c4ba807281af0a3c0f6851b01ad018e07381ed00ae018c44c40d7819625f406440c78a360f8c38d83a30f16043a031c0a1008e039c0fc81ed00ae2544056828f0a360ff441a88411086032c4ae80c71086210441a83fd014207e40f68951015a0a3c28d83f5054a2ffc0ba8b6300c62552063cb630746035c55d8a3d1326031c03a80590dfa12f444d8d1905de132418f811a818f20d44ae83fd12a202b428d80c70b1604ac0b686c6818f0e8c28d8951054224f452b8037018d035e05081f90a36039c4a881ed008e0ff40658041051e02b45b183a3190220d44ae85bf1a8e237469a8ccf00162f8c07d87fd01ae30146aa89d681f707e428d895103da011c1fe80cb01420e8c4aa883512ba0ff44a880ad051e07b4026850b0986045c275810081af33dc4a883cd19721d6c3ae8ba315ca11cc1bc8a2715aa05dc2718891195a235446c8bc717de2d540858bf3121e269458e8ba703e6074423281d71ab627845388cd7181e09dc4f6890718d62da4611831d09863122063ccbd0d8d018e031850a8143039c4a881f9008e025469a875b199e01040f6805719ee02b4147800b17462b942398379144e146c4ac8c7f04e21fd415284b70b3a2504635895d0ff62b545b1816d067a0f8c2df86fb0e3605dc68c82f7012e06e43968bc709562d5442088431122226c56080fb17fe1324464895516d605ac5f1874d086a2e4406f8bb713da07041198b410eb20f7446a89a5033e06f458e8cd70221011e07381ed00ae20ac05080e703da015c4a880c70252011a063c0e7105607b402b80c709562262063c0e703f207b402b8143179620ac47c8951015a0a3c28d81c912fe0ea40638899109e035a0e4c0e703f207b402b882b12a2011c44c872b029e0b52050c301014222620a1c0e703f225442c5804704ca254a051c2e708462fe202bc95112aa066c0cb404183f2039c4a88041014620345a887dd1ade12ac02b804705aa04a4395814e80af045407386070f1e20345338b5100ae247c3c888ef0cfe07244ae83e3014635bc0fc851b06d2254414781ed166602bc5b184ab0fba01045b7829f074600dc02c893d00ea162c1f389548223344c0ee40a392a225540cb86350222078c0514111822202bc59941118fc625440fc828f12aa07b40cb804106f600043ee851b16c6142c27584f51a1a0406147895d023e0f9c0fd404192a201dc14781ed12b22bc4056892112aa065c08085570082050c1bd404181ce2564408804112420d640fc895112aa065c4f984c91a7e2574578810109ea13ac28d8b630a2a35bc4c384ab01960a7c00e80730222111c17a8a1683bb0bac01581dd03e6356c0e881d708c9077e1478953033204a404a8265095205cc2c581de83f70b1c3f04095812a254a02dc05b0755039e4aa888312a1022602685d701120e8c62480e683f3001c4a841df8a36001c0a7825104ce26720ecc3f3092a0a7a055cb5f015506de00382510df506a662e8ac083431a6c34e87b8832b0b841c0874a830b29441a887c082eb02bc0b6c105155102ae66f871b0155056e1078432829f0a3c210842305b626f462182d2829b2b945138176828b05fc0c08167008e254a05bc95b09a6326a05ac835090a2572005c00b12a90256132895306ea0b5a043c1ed12be07bc48f816c80b7053c0d0403f832a0682005cd5d128625e46678cf7057e00fc4a8828f16d62e8c20b89c916aa254c5bf8b7d03b202d401081fb045a18c44e9805b15ca0ac405681f9178e02544ad8cbb01020b8c04389591902013405b895f0016246c41a89dd033612fc63582f3079a0e8c528813902ae0ecc1dc81451392254c11689431aba01bc1ec89b710da27ca0a2cd45028a101c69a8247030a19e20a2c145169e227c4568bba828b25641b083d7008e0512005c0b712be021c6408959016a02544ad82e319760afc5d18b6b082e016c57281f9178e27244a98021045a274c0fd8d5d128625e46678cf7007e002c4ae86fb09860bbc0ad81ef03c22edc2e6891f12ca0d940ba8bd7088634d45dd84b1029a02e4354823f04ae2e445268c6b128e0c843b5415b810e25644ae8d5d016a008437d80b712be320415f803f12a202544ad808119762e8c5b5841700b62b940fc8bc7015a0ac44e48953045a274c0fd8005128625e46678cf7051e2a945aa8b7d033608ac0ad81a907fa101c25f8d3518d60bcc0c2823e8353257417784c3034a06dc48f8443050e05344ef418597222b5407d8bd6816f021c4ac80b5012a256c17182bf12a20a3c04082bd0a5a25444ad83cd12a2256c04083a70326134a043cd5d016a0084404809512b614b44a880811392254c11683cd0ae2021c4e48953016a00841168951012a256c1e6852d010215c405b408792be021c2e640b78b9a247c4ff40959392254c05a8021045a06144af8b13030a257c4e48953154a2dfc5be80950cbe28dc05b8d7f123623c447a8549166902de4a180b5004225641d1803f12a2064c170805b009a32040c2895f057e2e8c5b5841715ca07e45e380ad056227244a9822d13a607ec6ae8979199e) (q (ReplayFast.packedGroup 6 0xf341728a5118d60cf43ae8b5514ea2e8c1bc852d010234d465d8cf7013e01644a8830d12b60f341728a510a5a0204023880d167a0a3c16283bb0229011e054895b02d20b944a883cd039a254c05f80ff0956011c44c40bf839a2d544a9821d007e25444ad80810a5a05a46a983cd05ca294404f8cf7015227cc188830d199e31ac19e875d1a6a32ec4bc82f7077604e4147805b0df208e403480bf10da26b41ec8256817f02fc4aa405992ba351412f8c81017225545b5818504be320467b8a75043a2e8c1bc895116661f8c0578be300160a3c23683b500b22f1c07a825512f2090a0c2cae50666312c5e3875d043a2544005809b01ea00745c8863112f20b3a04fc951013e0b8a05fca7517460de45728333178e002c15880bf190202e4560823f022303d45c840a9843a00fc4a8816912b60f341728a510a5a02041fe8b0f12ba1c6c147805b015202640c581110b160c7c0094111807e0ff410e895b0a5a05a4587895d0e3625441e682e514a20a3c054809903160e8c4aa84c3050e07ec0408a53189204441dd81850aca174c0878775143102a60ec803f07fa073410e895b0a5a05a4587895d0e3633dc4a8808100b62f8c0fd81d1199e31ac19e875d05ca0f345aa8a7517460de469a8cbb03d607842c58bb714a625e40dc8a3917de180c14e823f01522dec5728ad5042106e65e68a55040a06e2108ca27021505a64a881cd12a605a44aa8287042205a44ad804b12a20a3c4aa8081007e0ff458781d103f62574229809b1932345a108c4bf0f3e07bc0cd41d792a20a3c25f80ad0599074e0ec89d0819b2354066416992aa25440c981d280fb00fc608807c80b70a3c15e403f92a2255401f81d7039a254c4568899010e066a01fc95b049e016c4ad895103aa0a3c0f6847f12aa0afc28f81cd12a618e4456803f02d2084450880f712b9093e1e68950842325441c583890fc107fe462872e81fb0f6440680fc83a7256c040828f057a134c6a9405b83fe256c0e9851f12a202040f683cd157a016c07d41ff92b625544a881ed07120e2c531807083cf2574178883e819b2cfc161407d9a6a32ec03e80cc83b307ec0e88abb013907365f3895a832b0bbc261844f0891063661c800b182504b644d8a0d18d2307a04ec09d12a903360e6815d052d02de5728a27086902761fa8959009a0fd4160895d04420ff42c98a210a6234a438d87e912b22574261895107b2203404d809392b20bbc1b6836080c725741f282ed1292094c264889a809f256440483f51a7a1f34057853f00c6024c04e809f016e0334027862712a902de0f3895d1a022552031c95907ea02bc54c83cf101204b40b685f312a2065403140a792b220243f883cf0fd202bc2f98951014e02dc4ac88090fe207643ca853f0a3e079c4ac818d03f225440ff81e707122544040828f01410636137818d052225720ecc95910122544040851f0fe20f3c17283a4816f256c096816d00c60a4457b88c50e5229840ca81d9125a02da031ca5f12ba0f8c0318d6b0992255437d874c80c725740ec829f0df612ac031889a832b256440481f903ce0a444bd87830a3608441278487032a0bda0a1cbe1028509a63fe88e483eb2594134418b8516254205bc1f512b102c61f383e1031501b6058801500d9005e0088017016d051e0f6827c8027051c4a8400d80260032120c1ed04d90756147800719fd074e146895083070ae40ea81d2829722140a5402f848200bc0c142c5800e0b1201fc03f12a105ee081817a84b7096c4ac404180822542039c07312a106de0db895084a722b41294229845225420a7c007029d08e600382e880d700bc0354079847201e201cc0070071032e065895082db05b44a84053800e014a180c02f12990bfe017850485cf301c587404b92a2012c4af4293851e0a4a15ec00705790a9e01782a68497001c12542e3800e2c0a16fc00716090b5e0f6802f163d07de0038a3480fb07dc03e416b857e05aa154c2a904650946003825085ab001c38342cb800e2cda164c0071746163c1bc40f5974603d2163c4e31b35080e5e68a550946081400e86c6836f25740db894884032e4446c867903aa26942328b1d0402080a161c8d903aa07cc15cc20308c90abe5b582bf1746105a003c00712a108760038950840708740178202837b06f44af40b5816a257a0a2c14512bd0a8617f895e811b02344af4287923e257a142c2c912bd07f601781fc805300bc014418d805e06320eac02f03a908e60178238847700bc11d4115822a257a13ec9dd12bd09de431895e84df00bc1be426786ca257a131c4b712bd097e69f895e84af269c4af422d8836257a108c02f0b410836017850883f721044af41e391ea257a0eec67f12bd075e415895e83a3210c4af41c9981e04620dec02f17b906e62968a6482c3333c4bc81cf0421052e1698c1b0295051e14780750162033a0a1c951041a01c208ccccf0eb63032088c0c918c904060648d4c81f7020428f828f1a3a02b46a640e7910a0ca201fc95b010200fa017c02f12b625440fc8d53071604640f68081051e02866858bd105a5018e264874d12a9006600c810e808f066c4aa40198032007438b402f805e2552020c103020a3462017c0e712a207e4023809500c622cc25580a1008207b402b8077015a0a3c28d819301ae026c170836d0752) (ReplayFast.packedGroup 6 0xde42368bc704c212c44a880b7083232b446a8ae50c9a269458e82eb0476060c08c81f3181e08f45d389ed0e7e351c640829117c5019e00e83e300060cfc28d80210d8e254414780ad042e10ca032c1f912a202b400483e30a3600f4015800300ee0a3c19f8081079a0b9411380d300a70104083810909da12841098968807b07b42ab8539041900ae03b851b04ba07dc26c82de8033130c08b80a28007014c00b800903f2146c4a883e3051e07b4015847f0f322d8c50684c9007a019449680190006006c00e8105086601cc04183cf0dee1fc43f587c70f6a1ec436886cd04b100660f68951051e07e428d847f16c60f8c37d80a903da2544147802b03f2146c004847f16c61bec1f180650a7214cc3cc8a0d099201dc5f08823105a20bc5ff8abb0fd61fa41e783d9101a0064416882f17fe07b44a8828f03f2146c004847f07c609cc13c84e917420b4403480230246019a034c06f12a9006603483d9061a0bc40f3801902e202ec37a806c80d301a417d80310e2219ec06884bc80d30f8c153800908fe03dc1698069185102a64a981990252173c0b9814e80db0a4c1b7406592a207e43cc8a0d099207b4147851b08fe2d8c106827903322f84411882d105e2aec3f583cf19be2e840788788807b002423f81f912a20f8c29e81df17c2208c416882f02822aec07e87e8805700244a881f9002e01941e780e112aa064c1f3819703da0a3c28d83e3005600f40f68056807b07fc056812519be02a437d811f09d2283416880670eea0bbc0e186b48057333c004875d00a631ac4a8833d17c607e45d1801700ca163c1bc8b6b00c22f1c5f7860300160f3c07080ff16aa0ed412a8601007e25540c983e7032e1d6c67b85bf190200ac0c983e7079e0a3c28d8cb901020fe40ea84d301461be4036857b058a0bbc0728cf2805700f44f689a5181e2c7408c84cf0636060c0f98bfd0056351c4108823103a1da44838a1510da27ca07fc87f0a3604cc254824b086103860fc8951051e002428d82db084631144aa80a387ce1f82032c1ed12a20a3c029800903f2146c03280ff0aae015c44c8cd50956213405180e081ff25440f680ad14922552070c07712a604a413282d50076162c12e834080cb25440f6828f00a607e428d88231092212c37980a30446107c20e806503f207b402b89510a360a3c43b82df019202b403b800907c603fc2ab87f1025a09741ec84c90e962d8c21983110b1604142768789012613a4070806c81ff25440f68a4912a9017e65c81c880a7005c38988ab0ff207e428d895104e2308c3f583d9015e0a3c0f680571136226426488490ad210cc4f580c9024a04142c0404f808a005a017c00b0869002600b895904e22544056895100120a3c4ac8065079e00bc5aa803b06ea04cc25480530452262402f81a2805f00bc4a881f9001202544ac801710121fa40278d4707c60cfc0f6828f0a362d8c39682c90eb6333c69a8be318d631fc5d18cf70b7e03fc52c846d19722f1c0768cad17de235410040ff805e07b416489591012005c3ad8ccf12a207e4004809507c60cfc69a828f17c631ac63f851b174633dc2df87e900ca2d8c236872d178e03b45f78b91007e23540278d4705862e9c58e89a50cf200f465c808110ed02a60f68951051e142c4aa404f92b22024690872910ca054c12487b8807b11b400581f90a362e8c33c86511972196c4f684d304aa2bfc0d4400992a20a3c4ac81f90a36005c00482fd00ea099462282df12a604d44568809117a0dec3f48cd5130e019444d89411092211c10a87fb1192192432281490536151c48a86c2805f25444ac802f12aa065c3a28be1105a2ffa017c1f907c60cfc69a8ba312b2005c69e8ae508e60de44a88a270f3231ac19e8c7f19ee16fc3ad83f515320a443fa83cf0ff62b546a38177178e25540cb8941009e2edc01e89650eb21b145eb8b91199e02a4081817b0e5a2d54560818d13da00ba054cc6b18fe07e45d1895112b234f45138ae515aa05dc4b2847306f22f1c5eb8b91015e33dc054803b16aa2b040c681c111aa0b0c5d3812515b22c743968cb918a102fe1388016814f00dc08280a90396029a054c0af1311029e0568105006e262204fc081079a036204cc3cf097901f65318070809f18e402780a680b3335c0b240478ca2086201fc1c5039e1d6c4ed402d9976333c0e34017808e256400b83f505420abc15f8ba3039a2d540238959007e00b400b846d178e2dac1da8ccf18d6254c12f8cf718fe34d45f1800b01da2fbc12a816e805b011c4ac8017039a254c12f8cf7057e2e8c1578b6b005a31fc5aa8cbb08da075c1da81d3178e07440fd8be317de002c076825507fe2fcc03e8b7b120d00b602c800b0059016600b8be30b260a1c0ec879e805b005c0e68953008e256409b8c7f12aa2d5453a846d0b8a224c5db82bf174625945b583b502d6012c5f98cbb07fe09ec0ce8cf7005a241c03e404b96aa254c23683b503e9005e4ad8951059604ac6a9801709a61be452c404792a2256c10e80810a5a05a41e682e514a2011c00b848d009607b4147805b013208e42c582f88097011c4a881d512b5011e4ad804b0152011c0f7879f050d011e10e895102d2256c17283cd008e02a4528852d01020a3c056805702020d142558898808f07344a9821d007e25440b48ccf12b6))) (q (q (ReplayFast.packedGroup 6 0x76c156815c816319440164039800600e2055c00304c502a6001854a814f000c0e840a380062c3a050c00303f5027e00181d8813b000c05a409780060512046c0030119025600182868123000c104408f80060452041c00304ed01fe0018d7e80f7000c13340778006097a039c0030e0901b6001890280d7000c116406980061e7a033c0031689017e001856680b7000c46b40598006287202ac0030acd013e00181e28097000c0ee40478006164a01ac0030f3d00ae0018566802327b45c88ccf002200d2006cb410055000e4a88955001a07b41478883015a002400186d912ba254c41181428087017c4ad4035999e00d2016c1b5005900de27f8950806b086407189a4805706ac02c401598d624c2008cba304aa27b4154826b008d003600681f9012a2542006c955001a220c4a8400d801a25540278c6b001207b400582af16d62f8c00a88090022256c65c804303f2146c4a88d3517461fa469080ad0fe22b541fe883710722d8c3fe806101962dec3968175178e025c3188bef144e066c5aa8068802b00340088ccf1972254469a81f917462564640875d002a256406d8954802b00240018be31a8a25545b582af0016013c0c98c6b05e600dc5aa8a75076a35e40d9898102d609540c889ed181e07f2006c01112b625740018955001a049c4ac801512b9003600189510ab605fc00680b0802b000c1f9801112b6010c28d8a9907ea1ff405780aa802300ac004804b0022049c4aa4011805600241f4859502560b9424a8bbb0a362d844a883cd0102010c00a8011062a00c41a3815501cd0056015800907d2165409582e5092a2eec28d8b6112a20f34040804309a600d40ab8055002a052a02ac951079a0204015800907d2165409584d3006a012c4ac82e505a61ebc17a87cd052900ae4a880670102016c0158a5909a500ae0fc8ba312a207b45048b5514ea0de45f1800b00aa000c4ae8b6b1af2138c5e38bef12aa012c0228c6b0c060b941e6808103aa146c0218d35006a01fc396802b00aa000c4ae81f912a207b403382e5079a0204021851b118a01aa015cc81076a0954015406b80ae04040ab812c80cf02b44a8405592a2020402d851b07d20b5c03583890df1012e4a88d5312a207e4025808100860e241c580a080972544040804303e2012c68584d28097354c4a84043851e254201ecba30ca2082c0d84033857e2e8c025402981aa2572004c0430052015401e895103f2000c132895d053204cc28d800912aa065c01d8375095229cc0978ae105ee0b845f682e7084a34840aa803312b1010e0ec82208073005c667875b048d00a6014895d0006027415040298052254c31c8d3707e900a602a81bd000635144a9821d0a362dac4aa803d00da1cb44a8806718d60cf45d18b5514ea0de469a801712b2320405c800b051e07b40c98d7919ee2f1c01489ed00720bdc318875b05c2333c1da80f5172200fc49488d505862e9c58e89a50cf232e40408bd109a6010c4a8821d002e002c3e68c5d15aa02da021c3cd076100e601c895300ce31ac640802913da002c5b5821d16aa005c4a8826915aa02da01cc0a712a100a64a9806712a200e410e8ba316aa29d41bc8b6b001635e45e381bd19ee00f40368c6b067a02e464080031a8a1cb400b8ccf0eb60ed407a8b91008619444d280290232303c65c83cd014d00e64a9821d17462d5453a837916d6002c6bc8bc7037a33dc01e895100ce31ac19e806d0172320402a80031a8a34d43188ccf076a044401c406d92a6087402a806d037a146c0398d2107fa07b40654073843a015403681bd12a225544ac819301ad01b64ae8003013a0a82033c00903a6000c4ae405592aa015403388ad1ae2000c4ae4067832e2542032c7e50391015600b809d0da223a201ec95102060a3c23f8af88013005c38480090079014e3ad8c3e807f333c01f40438ca206d201ec95506562844459819712a100e600b872d0eb6071432880cc805731ac0154037800e099401c402b92a202b40018d45002e1d6c6678cf7000e07b41478b91007e23544f68651134a2c745d382c311c6355c6ac818308d2119c02a84ed13c204646078cb901020b2c1e68bd101f6027c201803500620bfc27483008013005c2f88c20800707b41f18003067e002428d8951051e01dc01e802b015a015c01b8103020a010436384ab138a04ac02982df00ea030c060858b127a02fc44d84c9054500de4aa803712a202b41478b5e806f01940338951015a0f8c28d803d00060cfc00482f7006e010c09e80f300da1134564898880db2544056828f085a085c2194067801201341f384c312a20f8c28d803d0056000c19f82df00f601d417b858b0146006401b82f1017e24f44ba8c9480cb01944a880ad07c6005c004851b0042113c17082ef0d6a1f3403382df00ea01b40d781ad07860f140488955098601340ca808f05ba3174316406d92a20f8c227800317160074010806700120cfc28d86c702560b7c03a858b002e0b8417786b50f9a128403b806d0792242c4aa82ef089e008400e83e309861b2408782dd0e0101b64a880ad07c6113c0018b8b003a0084033806d00120cfc28d86c702560b7c03a858b002e0b8417786b50f9a128401e802b00ee2554261804d018e0dac16e870102b2047a036c337021901a667b8ccf002e1d6c0fc8ba314ea) (ReplayFast.packedGroup 6 0x3c29881470191003e051805a800b25440018007004604c400280a3028e016c298822501ba02f400c8954800b2544001801b003e019c3188007026234d40118be319ee2edc5d189bf056e02b4147895d1a8e114400281ef05922db451c8cb917de12c4007853100b60ff44aa82b1027e03ac038882516aa0aec5c18419002201d410d8a6302c6069417883ff007100464a8802317c6001c00189bf176e02b400281ef059228e45f78ba3056e12c4033895d001e14c402d895501d62d5415d8b8308320a3c158882500e20ff40988b6d197211440088c6b1932004c21582db14c500664a880a3015a0a3c1588071104a060444b84c906fe06ea009c95100ea0a3c64c842b066a0cc4009401180ce351c00d801f0c6234d467b864d0071003e4a88007051e008c064871b00ea0f944aa807d12a10016001806712ba1144098809500aa00d429883fd0859000e4a8800312b2255402680ad00560e8c0028d7702da0bdc00780050042181c051805b0f22023a007c95d0986006404980ef0af500164a8800312b2255404d8951001e008403682e100462f8c0038ba315ca11cc1bc8ad5029a224c5f78003058e33dc4ac802b07461d7469a8c81144e00b41ec8975000a1fc46358b91007e2354008803b178500464a8802317c6001c5d18ae508e60de456a814d11262fbc67b806d1a6a002c5db8b5502162b042dc89ed00222c74048807f00ca01e2016c951001e0084036802b003a18c40118be3000e2e8c572847306f22b540a6889317de000c1638cf712aa065c4ac875d056234d464080ad144e2edc037895d1a8a051c0228b6b01d631ac017803701be2e444f6803d0ed206ac0b0402b92a202b4092400587b2308a001c95512a20ac401080ad051e0254002802d0046019c1408283199606040be8a6303de051c120807b05b60004015895d014e2dec29880030062049402684c30746011c04d858b05e212842528107089e1ad4364815906d500b64a8828f03d205e4144400592a2001c01180ad000a03ac5aa82c9001e00840368057032e01dc4ae8be30562289c5d1809515aa0494236889309c62fbc016895100462f8c05680050592001c0758b5508da224c5f78125001e0084036819700ae2504038807712ba2e8c29880330a620014007802100ae010463487770eea1fc43c88294806703b4021804f0fea2d540118be300da34d40038ba300162edc0198c688087010c02787f516aa008c5f1806d1a6a001c5d1800b176e00ca021ca691a320a940b6402d8056016c02583fd01420934572810b083200b40268041013614a44d08523003a0b84227809d023e04b425081890eea010a016c951015a04943968cf71a6a001c0058c7f17e62dac4838233182200b446a8091163a05741388245033d010e09d8052806723245b5875900660ed440980428083254405681250746008c0028071001e00840368057032e01dc4ae8047021213b4082810700820b84177844f0616047c25084a502be06244b4404792a202b409283a3001e0084036819700ee2574261804d07ce0ac4147843300ea298c2c582db05e20dac1ec89751846014c0c5877514d100164a8800f004201b40cb807712ba0f9c056828f012a07bc0f58275048201ec02f80a1014e14c45bd8003024a026c5d0858b009a130c1d1801d05c20bbc22780310f120dac363830b094212940d3820f02be04ec219400392a214c400780210482029c050809500f607bc003806d032e01dc4ae802317c634d40568a2717460a3c0058bb7000a000c142400596f62d5456a8ac115ca29d423682bb0216063c0428c1306f203b40218b9b179a080c103800517e9010e63f8bf319ee08cc608802d11aa024458e80b50fca1672018c951015a0a3c020815b0115003e4a88021015a0a3c04a800f00621254011895502fe0ac4038849f00f607bc18982db00be010c035820f159d00c64aa8951001e0084056817f0562008c24f8313006209c4010403192b2013425d836918460f6412d400f92a200c42768951030e003c074802312a202b414780470ba220942a98461092a0b84021403192a201244a8802112b202b401882a51311014e04a808301f1010e04a808700f62eea010c9510042005c01180ad051e021c41282b112a900864a8805d00860cd419c8323065e014c4ad8081015a0a3c034895112b60f34528852d0046020400b80ad051e025401085710272055c4ae8bbb0e020fac08d81eb08f211dc13f406989da10ca02ec95112b60f34040828f0979014e4a8895b015a2962023c951015a156415985d0808725544a8802312b6020400b80ad051e02540bf82b1176a01c424f81ef010e01ec16c831300be14c424a8acf085d00be5aa802e8047011c04a809f00d10086010801d05c2044a006c955004625444ac8009001a291a011c00912a225640268a47024e256c528802303c22544187849500ba12ec52382b5009a0afc6a7808905ee048464880b6801b0b946d9400992a20024535816712a6028c0c084bf18d632045f182bf17460abc0058b6b0b1e35e45e38bef172225641798b5519ee005c3ae8073076a34d44c081bf13da02c432888d5002e01cc69a8b6b00fe02a4004800b17c6333c0298b1d00f2010c006879d18ba241a05bca05132102260548088804725641878023004204e42e440b5843e)) (q (ReplayFast.packedGroup 4 0x3400489510006008c1558c8112b233dc006800112b632e40038ba317c625746a3800512a2000c4ae895900460f64009880d015a29ac0a88a63023a3652009c3d9004620344a8800312ba130c6d78a6b03ca05f4531883b05e206da002c00518460b24008857305e634d40b385bf16aa00e4236858d002900464a880030556025c2b9400f8006254414782cd0f2d003600189510046291a002c0af0fd100064a880030046001c04081e1051e08ac1178235000202cc2b98025004e004c6bb80ce8003254400181e1000e0204147822b000a005c11a8231046e2efc4a98d4f0a5a094404a800f1ada00644a8800303c2001c040828f045608d40078005002e0004006808f101a1e743ca808d0bda1fca006c95100060a3c003808103c22efc4a980051ada353c00683cd12a10036006895d0022113c031401984720e7c3d5839d0032005c04787950c0d0066008800d003a257437d812d0992111401483fd05ea0bbc01a8add0341004e4a8828f132202641ec87f08023000c4a881e1051e001c5dc862909da014406c400d800601dc006400f815a2542002c00312a2008c523400392a2000c003828f012a00144ad80170102003c4ae852d0192029406281ef010e01ec02c803516de223c534846b1305003e4a88007000a256c0408003051e) (ReplayFast.packedGroup 2 0x895b000a09c44a88003000a00340118001015a003c055895d0b7e351c635833d059233dc65c800717462f8c4aa8b6b0022018469a8bc717de180c3268038800725440018023015a001c5d1800b17c625545b582ab00c215cc12a816716aa0ed2002c9550006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008840400008040001000000000000020044020000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008840400008040001000000000000020044020000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008840400008040001000000000000020044020000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 86, 90, 101, 156, 174, 183, 202, 210, 215, 219, 235, 250] 0x400080008840400008040001000000000000020044020000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
