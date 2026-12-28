import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21642a819) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x108a0f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3344684d)) (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546685d)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2e45a835) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e3346584b)) (.fork (leaf 0xc21742681d) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1722d41c835)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11b806)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1101c7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec39863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x19e32c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c6785f)) (.fork (leaf 0x18624c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1da3ac728e3)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x10f1cb)) (.fork (leaf 0x10815f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x72064)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc05792f0)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x1b617c2d853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de344678cb)) (.fork (leaf 0xd219c23827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be35c678c7)) (.fork (leaf 0x16e29c4b837) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2744d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc48831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x87)) (.fork (leaf 0x1c22844e891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea15429845) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232462889)) (.fork (leaf 0xfa1742d855) (leaf 0x123816))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb355f2bc)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x10218428821) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62dc59893) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13625c49883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c434851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c31847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744a81d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1722dc598a7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1742a81d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63d479873)) (.fork (leaf 0x1722844c889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba15426845)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x20238460881)) (.fork (leaf 0x14227c48821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb956b236)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232463889)) (.fork (leaf 0xc21742d855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x111195) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc5388f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x116a2b)) (.fork (leaf 0x19224444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb155b2b4)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021842f851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa25449815) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61d439853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1bc33847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac2682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5702e)) (.fork (leaf 0x14e29451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11d80a)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1101ef)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1822844f89d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x19623c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5563234)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619c31823) (leaf 0x12789e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744a88d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746a89d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0xde19c2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11f88e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b21642a819) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d638c5586b)) (.fork (leaf 0x13625449883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a163) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6334658c3)) (.fork (leaf 0xba1542681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f470881)) (.fork (leaf 0x1822844f891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19a2344580d) (leaf 0x125643274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8569236)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19231c62889)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde19c17827)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be2844f89b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc758e3)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba344668cb)) (.fork (leaf 0x10aa13) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d88b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1101e9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1b616c2984b) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c63897)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x20220438861) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3ac668cb)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xbe16c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4f01e)) (.fork (leaf 0x1822844e821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d234464889)) (.fork (leaf 0xfa1742d84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc5388f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a433829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14227c4e899) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d639471863)) (.fork (leaf 0x15623445883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb4561234)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe61ac33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2744d81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4d82302)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d632c5586b)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1a433827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394668c5)) (.fork (leaf 0x16e2cc53897) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c457831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x85)) (.fork (leaf 0x1c22844f821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xba56d236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0xc21742d81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb255d2b8)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1021842e851) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63b47586b)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae33c63847)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61dc39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1422741081d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d636c6588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x6704e)) (.fork (leaf 0x16629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbf57723a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x114a27)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6565234)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e88d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2cc52835) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1322240c809)) (.fork (leaf 0x1111a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc6d8623e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21e42c855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d638c6586b)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43d875) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2d452835) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023f478881)) (.fork (leaf 0x14227c4c821) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb7d68236)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151c7)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39853) (leaf 0x131832))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a2334658c5)) (.fork (leaf 0x10915f) (leaf 0x12689c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023c440871)) (.fork (leaf 0x1762d459833) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x73066)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e324638c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233c6588f)) (.fork (leaf 0xee1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c668cb)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e22c457831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x4e01c)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbcd722e2)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0x123896))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2fc578a7) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a433849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11a804)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3446688d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11620c05803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b61742d84b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16625c49883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c428831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c31827) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2dc59837) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d63346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22844c889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde19c27847)) (.fork (leaf 0x1822c457891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5)) (.fork (leaf 0x1822844f821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d232463889)) (.fork (leaf 0xc21742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23bc758cf)) (.fork (leaf 0x114195) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846e8a1)) (.fork (leaf 0x15226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021842f821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc59893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63b4758cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1bc33827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1be36c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1b235c6a8d3)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d636c658c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e434839) (leaf 0x134838))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x6604c)) (.fork (leaf 0x16629451883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11d88a)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1121ef)) (.fork (leaf 0x1ae27c4b817) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f89d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15626c45883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5d64234)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3346284d)) (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746689d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114621440))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x107145) (leaf 0x12222408809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16228448889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc658523e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa334648c5)) (.fork (leaf 0xf617c2e85b) (leaf 0x120810))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x16625449883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b22644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x20230440841)) (.fork (leaf 0x1e22c4578a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844f891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2744888d) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8d6a236)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10f195) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5588f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb0d5a2b2)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a23346584d)) (.fork (leaf 0x10c15f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63bc768eb)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e80c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1b61ec2d853) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc5588b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xce18c23827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1161f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x20220430841) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de3ac678cb)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d633c6588b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x5602c)) (.fork (leaf 0x1c22844e821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xbdd742e6)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d236464889)) (.fork (leaf 0xba16c2681d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14227c4e891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0x19623445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4d62234)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3446684d)) (.fork (leaf 0xd619c31843) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d459835) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11f80e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xf617c2d853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1a433827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xc217c2d84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2744d893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c457891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1101d1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7)) (.fork (leaf 0x1422744c821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11218d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0xba16c2a84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2c45788f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc758db)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1922a444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021842c821) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61dc39853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de33c6584f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc6d8d3)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x1da1b42682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x6a054)) (.fork (leaf 0x1c629c51883) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba15422815) (leaf 0xbfd782ee)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19e3346588b)) (.fork (leaf 0xc21742a81d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023c4778e9)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844f899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x13a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb6d66234)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1c61cc33863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2cc4a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc758723e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfde21b841d07eb0f141e3821a87b70f6c48083f3925608da1f8cad913d21cf2193c32704350fbe2a8809b04810fb607d80fd04690fae5a0878687d3234c46b821c87c3092c593824687bf22a456e43db91fa081448043cf95b62b4c1c6844504360bc41aa43cb86f60efe1de83b904350e3656984450707020c061437f8aa22b8a1bdc32905c9024656984450122030a1b9c3c30782086a1b8c38f072a08d21b7cf811f210b7e16f8dbc86db0b7c6dd436185be36e21a7c2df1b6d0d3616f8db4856b0ad466b434b856a33521a4c2b519a50d1e15a8cd0868b0ad466742c5858a33221a1c2c5198d0d061628cc486330b146614317858a3302164c2c919590c561648caa86270b2465443118592329a187c2c919490c360058c9c85ab0b54625430b85aa3122184c2d5188d0c1e16a8c44858f0b1c61542cd859a306a17ec2cd18310b3e1678c0c857b0b3c60542b797fa0adc15e8bee85f30adc5f542f795a2207a17acacd0c490bbe56582f6826b2b2c09a409f959e027a02dcacf00b50ba64088ae085cf29dc30f878685cb10bc20e42e38cd22acc3e542e18d8a1b1c57842df9b6200046d942dd810601e216cc9bb137a087216bcaaf141d0b4656d8355009e0d72165cc23184a1882164cca104da328a162ccbd197e052e0a58ae28573336466d817382e62b5a15acccb04fe3332153cc8d1916318458e8c628017313c00582d305aa321c1538c3b1896316c00582d5058e321c1538c8918de31c46308c6318ae312416b8c38854f31e463b8c31163630ca005c2d905ba0b5462682d3187e0b4461782cd18420b2c15a82b9058a0b24153800b1f1e3e345d8400b80162efa153c2a717990b261648bd6858b0b145f242b985722fd215ac2b518090b2e1658c1285bb313c62f42d985aa0b4c1638c7318ea31846318c4f18b6312c61e82d79856308c58a8c24856f0adc5ec823917b50ade15b8bdc85ab310413b8c4285a70b1c1688c2c858f0b4c16a82c7057a0adc5ff8c0117f22fb45f78be917ba05345ed42d5859e303a169c2cd18390b4616882cf05963042168c2cd183d0b3e603800318110b3660a824d182d0b2e15a82c718050ad615c82b517e50ae616282b917c50b1616482c517a90b2616482cb1f1a3e2c5d742cb80162ef2164c2a717950b1e15a82bd17e10ad615c82b517c10ae616282b917a50b1616282c71f163e245d642c780162eea162c2a717910af615a82b717bd0ad615c82b517a10ae615c82bd1f123e1c5d542bd80162ee215cc2a7178d0ade15a8bcf056e0ae47c28f83174d0ae60058bb4856f0a9c5e142b5856a0adc7c38f8517510ade0058bb6856b2f14153cacf1781002e5658bb2801300245b4800a851f00245b3800a850b00245b2800a850700245b1800a850300245ae800a800f00245a3800a800b0014580800684ff001457f800684ef001457e80068007001457d80068003000457c800284db000457b8002849b000457a8002847300045798002846f2b445668aec846b2b3c5658aea843b2b345688ae884372b2c5678ae6842f002c5638008842b002c561800884232914005420f9356002a106c837000d082e41a8006841320cc00342079062001a102c82f000d07ee416800683e320ac00341d19052001a0e7c827000d0736412800683971fe400141c98fe6002a0e3c70d000d0716385800683871c2400341c18e0e001a0dfc705000d06f6381800683771c0400341b98dfe001a0dbc6e3000506d6370800283671b7c00141b18dba000a0d7c6db000506b636c80028353192c003419f8c92001a0cec647000d066e32280068323190c00341818c82001a0bfc63f000d05f631e800682f7183400141798c16000a0bbc609000505a6303800282cf181400141658bfe001a0b1c5fd000d05862fd800682bf17e4003415d8bee001a0adc5f5000d05662f9800682af17c400341558bde001a0a9c5ed000d05462dd8002829f16cc001414d8b62000a0a4c0070b5e00120a2c0070b5a00120a1c0070b56001209fc0070b52001209ec0070b4e0012096c0070b4a0012095c0030b460002093c0030b420002092c0030b3e0002091c0030b3a0002090c0030b36000208fc0030b32000208ec0090b2e002a08dc0090b2a002a084c5910011041e28580088203142400440ff8a0e0022078c5050011039e281800881bf11c400440d988da002206bc46b0011034e234800881a30c5c00240cf8626001205fc30f000902f6186800481770c2400240b7860e001205ac2e9000102ce172800081630b8c00040af85c20002056c2d3001102ae0ae80048153056c00240a782b20012052c1570009028e0aa8004812b054c002409382a2001203ec14d000901de091800080eb04840004071823e0002037c0b7000901b6059800480d702c40024069815e0012033c0ad00090196054800480c7029c0024061814a001202fc0770001016603a800080af01c4002405380de0012028c06d0009013e0358004809b01a4002404980ce0012023c0650009010e0318004807f01840024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb3a184c3090e661cdc1848c4f059e31a462883070c520b2c17e82bd0c8a0be45f38b0717d11cde1848c6318ce313c167473398c2319c62782ce8e63077c396c2bf0525068e0d18ad68e5710f44b4841e88a31144570471b801215bc2c940f581ea2b52388c93f128a2bc2387c05304691c3650b8b95141d19163228bfa8c6f18dc7aa470b8c6e3d4a184c30919050b2e1658c268c5318a461a47098ea62b62383cadb006e015c1ab470586520cb418f8679141d1c0e406898111f91c064438ada8dff07a430646fd9e5e3cc427d8ae28df710dc21e8adb0de3203448246ef9c4a0e5c713460d849a0ef430646e39ab61e746ae46e19cee24b473c46df95b60d5405f83568dbb0efc21984228db71d440ed82370db3001411a46d79b2e0b0c6ca46d59ad235ac6ad8d5d1a9e2d0c6a346cd9c4a22dc713435986b22b6a363c0c315a51a865478ae3060612a234fcadb06ba2c141ac469d87ea14da34dc57705251a465378a6b15e11a062108b4f083519fe56e831f08aa16ca33dca330b22283a33cca3315b919c6494892515e119ae56980cb160a031a325c24f0491080e14f828884030a7c14482030402086a22bc45508ae2b54324c6390d4d191e0b882888b7b04cc29c44a395ae04cc15481a2874f2b6c0ad816311050e1e2f285e7061b0e1c56e42d38e421c8c10e42c989462b8a163c2390b790b1638e8715043904ce0998ad6856b38941d38e268017191c32482b5058a0b3465d82c90016313c1638c57061a0a9c635400b861a0a9c1698c6f190a002c64f464985723392323cce919ed0c5615c8ce2859b0c543238309190a0b341698c708c8f326c1848c8118ee31e464c8c8d163e322a184c2cd18da313c167c2b718a50b3615b82c718b10ade18486470c920b341678645056d19261658c288c8f18a461b464595b2191456a8bf90bce2fda322cbf700aa2fe2321cda3000e3692320cddd000a377a31fcdeb0c7e37ac1968dec8c7f2b6c31f8deb067237b231fcadd108237b231ec63d15aa3ac422d8eb28c7b3ac44d28eb28c7718ec5708f2714523c9231dcadb15ae3c9426f8f268c6f2b847a88a751e9d0c2e7b8828f1ee50b567bc80091ef50b4e1638c5d05aa18a41698c3a858f0c2c31b82cb058d18de3148c388597308c1658ad3011e3092316c62d1ba2373c1828ae28c5b2b746e7881d1ba118ae237844b14b118a6618809d186518966458c8d0da61b3c11b46199c3e38cc71a8e251c4e38645aa8e0e8c1b021403c460b846e09dc11a460994e61d6c530460790162412302c10f0469180e4be897715e117fe10582368bf722e42fd45fd942e2e5c50845fb917e08da2fcc5ad0bd907ee570820b03f6273a2fbcae115ba202c4ea81f1041622922fac14b013a1e4412045f395aa16ac2f8c64f0ca208722f7c83d144628521dac3b5116e2b6a2f6c85310b210722f5cf0509563c1a2f4cad90e7a17340b282368bab2b844e88b8f13a5174656a819103521aa22e7c1dd15dd173656c853503761cf22e5c3b7075a08d22afc1410abd16ee5088b81143116e653a8ae08b6f2b5433485b58fce1a9a2d9cadd06e208d402283888b632b5c0b884d9034916be4d889b3043916b641e843715b516ae56a86ab02fe16a635b82368b4f115420f45a583c2078c10d40bb817608d22d1c4d109aa2bba2d0c69d15a5167e58b82268b3b094409882288b37033401c8ad68b330fb411a80350199165e2a28255044916560f180788b23214442b821c80ab015456c458f95ba0e1c1c58b0d0b1b269456a458b9192232c11b4589901a25a446e858794e223f22c1c901171e240a0bfcad50d5605fc353457986e20d5a2b6c72d15b115ae4e68ae08abf0944124455d8482091c049855b84a608d22acc08d0185155e4a18947046d152e3a58af08a87288c4228a108a73088c58882268a6b1ce456c4533834e2cac0d0405580aa17ac56e42679ab6099c6ae45318daa1b5c578444b91e6112a297c843043914b632a89608a571d045b6873e870b0e1456e451f9a2634a212bcd5b04ae3572015c02b15ad14765b786b08a3724845bb891a81ef03dc56a451582d206bc10e451192422de448f4507918e141a286c17d03361ab2285cf3905063cea284cb3b0511141e35d89ac81f303e456a4505846e201c48240f395aa2c64079450394ba2e2453144ff883e2d5c20d409d813a18ec56a44fd9c92397a27ccebf05023b0227bca33143513ce7ad84f2891f123c7b244f3891e3d8a235c7e70fe211aa276c4ed0d5913be1458b37050d13b65b686ae89cf269c2f2847e89c7193c30744bf902e247a256ca15174a284a24dcadb110a2e4c4414499926e2bc2247cf5f050a3d82245cb5b084511fe23f8ad488e32b542f28470890b1dd43b9821c88d323b42344483954e2b0223fc6a716f61aa2238cad50fce194c353446f8ee21dbc10e446d90320872235c1f9050d11a6475821c88cf07ac144446395062a2457844619032228a22fc91f173a246212ecd5b04ba3572228c80d14e22732225c8f104390e2656e838916960e121c4c38915b9111e22a8adc884b0c8c18e821a881f2b7411b83fb102e22aa193c32f064d102e48b81d1123910163b2840394ee296a200c29b03d60a321ffc1df05210ff6569808d0536031a1fdc8b5116208da1f9c92707e50fe64b5896315e1) (ReplayFast.packedGroup 6 0xaa409781a2911729c44d78a5a911319843074887867a0cfc10d4885936e26e410e4883936e220640c87a890e725a447e482195a6032c58980c4901f3b8477a434f9da63a9c1a747f79cfa3a423face531cd91fce7298e668fe338ac72047eb85fa38523f2cdff1c29190e6ff8e1a8c7f190c31f47d79ac235d23e3cd611af51b6e1b98d4a8daf34dc6a546459a6e35421a2c3451a5119066768d0485730ae467f463b99da33fa31bc62d0fee39a2316c62d0fea3952316c34d0fe6390a1a6c3190dae38b218cc2fd0c82385a17ec62d05fa0c641a68dc68c5b18b470042fd8c160bf43f88d8c8c1716043f58d768b0310943f28d62884b0dcc3eb8d4c86e70dcc3e38d3886e70d143228d2a868b0c5c1a28d14862f0ae418b8d0085bb0934009837305b90ae618782b919dd00a6007800d0472012c21280288a0f25ec140850680f3093404181f700f10ede1db88bd118a0eb430545018e92075436d44e391da184c12687670c6a138a232cabb13c90dbe55d882080bb119402e42fb8a020bea09bc581026d0ade15b880e85970adc63e82cb0c76324a187c2b7061e0dbc63f450b8a1618da3fcc7f90c6d1ff628587fc90d71fe43fe48699e063c52433cf011e2921667818f12909b3c0478948439db63bba41bcedb1dd920d674e836c906739cc74548319cea3a22417ce731d1120b67248e609057388471b48299c4638da413ce231c7120961a48e0a85bf360416f48239b060b7a40fcd591ad920566ab8d6c902735646b748119a62350a005c00b1a41203e63e830e856f203c15b8c54901f314463442d59ed20b521a5cf6705a90d0e7b48f6c862b3d9c7b642cd859a342217cc2cd1a0d002e166800b1a150b3e17c8cf0859b203c18a834b06860b3c1668cb8901f0be467a47ff85f233ca16acf6b05a9123e7ae848e8c6f3d3431b47fd9e9618da385cf490e151fee7a3870a8a173c8c28547f99e42142a314cf1f0c5118f678e862888bb3c6422e436d9d5e0db21b0cead06c113e675584f90c7a3ae227cc4f91d8d1fde72887f59c7e1fce71486d79c2619063168dfc869337341a443479b960d1a1a0cdc9068118fe6e283188c5b0d3431f86411b8618b46e946418c82378231fc63f1bdd0b7e6c982de8623364418843079b1e0c1a321cd8b05f90d363f8834d0c86362436b8d988c87190c6d347f19ae61fae6af87e59a921f5e69a87c79a4e1916688834599fa0c5e15c8cea861f324416542b98c760ae41a283171966323c18742b98572337231dcc7b06df314463242bd97d20af2185cbe705790b561b782d506163dda16ac2d51efd0dbe1b7863b06163dd231dc2d51ef9142e2858f370c763cb2285c50b1e8118a63148f350c763caa314c50b1e7d117622e8f330c763ca222ec50b1e790db61b6863d1d790db627c8eca86c30d8431e8eba86c313e4764434f869e18f475b434f89f23b121a4c349069e18b46ed434f8c8237a21a4c63f1bed0d1e1a383490c5a37621a4c6411bcd0d1e31f8df486830d041a3862d1bad0d1e3208de4868318fc6f9431986320d043168dd4868319046f143198c7e37c216fc2df06321b5c6d043198c8636ba188c36d06221b5c6cf43118c8636b2183c361060e1b5c6ce43078c8636aa17ec34f05fa1b5c6cd42fd8c8636a217cc2f906920b3c65b834085f30ae467042cb85960d1c18c831119690b2e15c8cde857b0c1c31482cb05fa0af417c864486bb26e4375876505b50bae75184391d410b464d28ad508ba268456e40bb80022b6c1ae82d101760baa054c18d15b6063c05485788a9724a4492854b07e5111e423884d107a111c20d47c38aa22b8a2cac24d0136165237dc4330df51efe2198a710df5181e49e8606851f0a3c54f8abc8b1b0934040807888b71efc22d858c8f7f252421047b98bfa285c27d8adc8f6b093404d80788b3f0944098859f0b39120e0fa82bf0af6060c14940098012120a2c2c24d09c5139e2738ad489ab0a6c1ff41a78e9207546468c8b0d861af436d811315a5069621a828f09aa15942c240f795ae069459081a681e703cc07b450d8a1a2b5205cc27701711cf639e8ad88e871d0c56c449f893e2b8a39fc73f15b11d063a08ad88f5300043fe47a3939e2b823d0c28515391e7e4518adc8f3b0a3c2c240c7818e2b4a34bc69715a51a5634a8ad28d331a64569464d84ee193204fc09d013d1e5600082ea8c03000c300478d850226b23c5c88d15b51e264458ada8f0b22b456e4783914a2b723c0c8a715b904a6136812888e70a04239477f849a01e2060c0c115a5032e0658ad28187030c56940c5818a2b4a064c0c915a50d561aa8ada8ef708e4014435386a62b6a18dc005063512862508ae2895312a457144a7894e2b8a252c4a515c506ae0d58ad68dcb069456b4073800601ca0d0c1a115ad0b6e13686e4800f001c16d477986ba2b6a1adc35b15b50d5e1ab8ada8ed72744570476393a62b8239dc88315b51ce64ea8ae08e6f221456d4733851e2af2358c88915b50e2e1c58adc87030e0456e46af93962b82356c6ad15a9183e126860e8d571ac456a46a78d4e2b52354c6af15a9164e3548ad486271aac56a43098012164a01dc03b15ad0b3e1898309192a325c6468c8b054e1ccc1848c95054e322c6468c970d7a31e463e8c67189e0b3a399cad3020631dc63e8c67189e))) (q (q (ReplayFast.packedGroup 6 0x28e0d180a30dc9029611080a504492a3e56d82f30ef128f62f28312903b01b4033821e860b20741828adc936f04541878ab518ed20d61df896e8fff15dc44547f994ee2a4a37eca8f11fd0d1637e8cf915a628f46318ce906890c2e18587f885d70bac41a434f936e0bac1a7445d8616117227cc2eb09f118fe37e87fe85fb262431f42bd8dfa262415e82fd1c350d064c483408b031bf415e85811af50d1e4c48346904b262441242cf8dfa0b3a166c6fd059918b615e89890dfa18b473343198dfa262415e83188fd70af437e89890fd51b6e37e82bd0db5109637e82bd084918de15e89890dfa18da1a6c2bd0dfa26241a68e4085730af437e82b88c171bf415e860a967b0af437e85811ae92cee37e82bd06890c5e37e82bd062d0c3e37e82bd061d045637e82bd02290dce37e82bd06e63542408c00b102121ae185886a8a170c2c28547fd86161ff2314c30b0c5118f6185863c908726dc4214837936e20da1b0c2eb06c10db61758e9f06d92ce64db8ed6966f26dc76c4b338cae196c10e4b2f828e04a2596c2bf09a92cae3e88b1a9653194438e88b2964b060c0c2821a96471c7c33d4b1f84ae35a258eca1d14422bc23d3cad5027e17642d547a58f4e1e9411b4b1b8fce1c643e54b1591fe2e2c4804b1391c2238c10e43b79c4a0edc7134b1195a610dc01780c2952325b45484b0f95b60e5401a835a8f731ee45714b0b864a0cac10d4b078eda2a3452c4b058c62246a581c16b04052c0655888a495ff323435e8c8a95fb15ec1bd4afb95b21f9c3a142f9910a0be410e4af99e223bc477c4af79e0a27847834af5857e0a32579c9af155e298a576c2a901852bae1c8839315dd2ba64ca896095cf0dc4180838a8c430ba41f3862111f92b96046808f11f9032656980c51622032256fc08704a608a2568ce1115ba38cc71a8acf8dde3864566cdf91c052b2e7178e310dde37e43f24ac9891e1fec2798ac4907f20e441f821c896b12d45714a299446286217ccae114e220142b5400b8dfa33e417c800a936f3b344df8ece8dfb32bc0998cb086171bf456e8f3114510af656b89b7057a28f456985c9061526de56d830b007a0af2175c2eb136e2b6a563c98515a52b167b782d4958705bc0254ac182e22afe27584ce957b2b4c14f802d01852aee275849e808305bc54d402b808200ac3bd49e193c2277c11b46678cce177c1634ab5991a040c6454aad8866109a555cae10dda200c2b54aa38cc6199c10e49198412073c48c404b80962a6a54ecaaf135e299254dc02d0ef5055e0ab81610b252a6635681550d4d24de0f8893691472b8456d823711462024105878a952f2a344d648f195a61adc2e388f10d332dcc34c4a958d721aec57848f191e22b4a549c2e91523187c47e4a8f96ea24122edcad5046e176c2d5463395ba2b6451985e5058a22aa2c2c6330b0929be56d8ae113aa288c4798a6e945328cc56c4a2594522b82147ca25051d2a2e56e8a330bca1e7a373c21d058a1bcc3734a8786061e52542c0310ef51b0656a863908fd1afe36086bf15e126a615389a894eb0a7c0b8828a94df2b6c1fd823710121e2a528c39d046929362a88536948b026c03c407b812e01ea521c0830f6929062dc858d0102067e1178224830306040cf859293e72a244f942cb951a18e448b42b786560c940fa42a7833605f42c94115856e0a9c1654007822a001a51fc32b064a07a251ec30b00760af251dce2f1473380c70c4a379e0a2784783404d818e013406148b595ba22d44a146e785b21b9a517cae305922d2c2534a2b925618bc48e4a279dca3be2505cd0d0ea2343a4ffcd331a7527ee5268a4b141d27464dd89d08aaf39dc2ab8e7893e728bc00449e5920a067447e49d595c226bc4e9c80d1446070a4e8c8010f51273e19b8331043507d60fa81f7043507a60f381e90435273656e878117220f7a4e5cd0d0e92343a4e4c55515c526de75089811d4526d657089af14461bb422849ad94be2e9452e49ab8bca2b524d4c5d11201269e30b821c8c47188c30f80c2823332346458113023208d24d2c2db04391b9e10e86e705b526867378e84932f05940ac874280f701ec3bf498b827e04b40ac85e8931336fc1748dc092f7056c0a9859292eb06fc3a0497395ba0fec11b88170f0925be219841c9287250c56e496b9dd23bf4787496788aa106a4acc15902c6164a3cdc79b046d25360a5849e928f10845a8841c928b34ec6a7494392762e4456e85dd14660f7a380c70117161ac249dcadd0bba28cc3c04937841a247a490c3f3046e205c49049358c26183a491c4330841070e2b581c30e71244e1438b2b051917062e082c692231aac5bb831291e72b6c511880d02bf1cdc0af878a8a0b0f6c1f9861d0a0923c62e386b70b41237e56a86b50c5e1ab246dc80d150223f2467c6350c1d233638f820315ad232e46188c115e12326540870291772b6c26c803906a922de10e8717058d22ce2e182c68e2f1c5c389821c915b05b410d48ab8f3e1e040e785e8915300b42ac48a78586027435348a58e3228cc5074873901a21ca451cae10e721d8c40486ed046d081e3b182070ad5228614d81df0525227e5398a5a9133188456948958a82225452d455995a60aa42ac489795a60aa404080c290fb11f423d821a90f321e443e856a912b29d4570488d95ae) (ReplayFast.packedGroup 6 0x26cc5de44b59ad21b5437189fe833b067447b88f502bd12ce25984b50469144640b89270a21310e56c85e50fce1732462ce25118a389a620c2571ac92d1e25a8b46987f14fc3ce48f991f223dc2b54a519c4a389c15a8a50924328ac4904893912617a25a3c4b3168d30f604380cc81270afc12380930481025604a84a8987718d43534b5396a60f6a602c92718092aee55d8ae2958b02645624c3984aa093c57740f5813203d261bc25102822c623dcc4eb0f712c3656e838b161a0c3250fca1f145a286a61ac7650ece08722c5ce250b16389a4a1c98b128530ce27d84b7142d2ec61298087176130c64778a58985f137c56b4bff935e2abc5ff4c2d900e24f44814c2b9b0e0ab46c242cd859a33e468144fb89f62b8a614c8851349309e1dd896e984b0a640b8873098471b0c3648236984315ec27f4c1f82f606d410e421f83c211e45974047811a0aa41108b35043d00fe023803f035530764d78ae098372b4c14d8a749833109c21d842d15dd0e0e569838304350bfe17f8794982f05d40254c158cc2199410e4b8b935e1214532460f8c2a183a4adc95b065a107205cc2350ab6022c035c06700d62e2c05c4c1399d2190468c8cf90c75304614f828a8a132b6416182bf13561cf2145c5090515303e4808b15181b10e456d4c0b88aa273c27f4c0995b20b1429a4bfb8fc6194c35649318dc23a0224cc931093103e64cc82d1083d015607c805515a922ce16388b317f5301e0468220980b202c37e4c03886a2bba600c29b05112d0e3288b4315a51b0656a899f0d812c5e1138b1704512ffe46e881e97fb151c3ce4bfb807a2b6a5fcc85b10ba11ba5a1c29b0511207e53888429027207c4098d5b1aba354c5a18d4697ef2b84539856a97bf25a446e8960970f0a6c59bc1eb052526260fc8af49087296c5c38a62906f31dc627811486db0db4421434186da20da183c30706810b361668d1c90872cdc42144f9966e3baa1a4c4f91cfa3a5a1a3c34713120d247064bd9868e382259cc3471c0d13e627c8b3886c33a6c1b04a3595c613ee27d8add146a2b62156c2ad15ad2f2e2d78bca978f00545e343b1824e0ec217cc2f915c12cae3298b2a8cc7234430b8662975f25fc5ef4aed91aa2eba004ca3100111ffe2bf87fe8f4f04f43d345c58b862b4c2e28aed15ad274642289d0919b1c644664b658ca61f7435c8312910723ac44148898ebe185c44443fd95a610cc1fe42dd801a0b72199c33317b12ca64258b28878311ec1e048e991d2198a4f9cf051e0e17ac5b2499d933a27ca380c70115b52fd60f681730f7a0a1a17ac08f05e90bbe17482ee8c8318fc3204bf390ba216c10e4bf1901a288c39b4bef85a226542104bed95c229c41034beb951a297a078c0f115dd2fa623b847904352f9e3b08a5a97cb1e5410d4be1951a2f825f1c94715b92f861f08ae297bf187c5eec80d1502241a5edc80d15b52f6623b8a8697af3a641b04bd58b222b725e9c55514c52f464de8404979f179429a4bcd89ba1e725e5c21d058a1be43ab8bbc97932e6442e82d914b12f1e43e8a86978b26bc5388a629787235453b8bc18eb62a5a5dfc8d5151a24725dec6eb05b52ca62ef8b2893cf2bac3bc497595c21bb42b587a313ce071c4ba4bbb952a0c4a319cad915ba18cc5454bb992f21e32319c8190c652ede15f83e08e6729fc3994bb582c205543a14bb38586244a526c1f914992ec60f58bac975f29dc5d54bad853608925d5c75b16952ea62df82c6974f11542134b9f853208925cbc5af0b750bae1758836972737ec7014b8f87420e945774b8d967633e22f3c4d915d62d2207cc5e715b103d656a80f5161a03e25c5c06100ca08925aace8113b32ce474a84f880df2764783406b80d601bc112406780ce01b41124ac58042006415f855c820b008400f8c8d191604640828ad315fe2b52434cedd1dca3bfc434886b091e2b1427987fb15f32be431e484994fa1cca1d2ce25074a389a1d8c5af100a1ea21d0ce271c4a0e841d887f795ba1b3456d43b59c4a2d5471343a5876a0e9456e434f8fee0d3a297c8490a5d2e2656e899b16ff17943c04b7995aa266c3534b7593362dce4b68960908305ac0b7821a86730b14507432d86720cb456e884115b52b466a78d64936f2b4c63189b692d718f459b896a8c3318645684a9194ee2a42004c7ef00112dc612f82348ab709442ad44a78776150429b40bd893e02f425348a995a610cc4548ad296db28b4518867091cb2394474821c87830f04178831d150d0cbe0c2800d065e00bc5b34b6983be165a276c4ed15a92d9e3bd821a96cb12c457747a59ab61e946ae4b6395ae0a7c3724305860a2b8a5a4cadb06b22d241ab4b618dbe1c1c11a4b5d966e3ba25acc08d0b112d5e4f08ae3028e28ba5a9c61b046d12ce2598ae296a304cc3574b4f8eda2d2e5468a6481e71854402821c808b0114079489986e20d62047c08f1131068e56b84d903452d1e4f080030469068e01c81a285932b6c190857882772b8c09d8129014e0b220dec1bd0e7d2d165398a649633092458c82449683217442d84849037206c254437b8ae60dea59fce0f15ba38bc71886cd1bf61f92104c71915b1057e3c5815f041208da549c981019225fa331c663119d29d606180670189076e2bd8a7483ab343468781d503b608d22d4c6b50b51)) (q (ReplayFast.packedGroup 6 0x1dcc242846b0b221ff2235c4c50986130425b84c715ba2afc571437986f62b84558837911aa222a1bcc8d5190e2ac457089af14e20dec5318ad908d6272427d84e115aa1f9c2f2853502961dcc2608cef06f22aea270c71915b111ae26084b7098a131c2618add157e2b8a1bdc4c306f6194c6128ad486f728345588ae1135e130c27d8c4715d20dec1dd83c90a3214a45718b8d09c213a450d8d0115b2288450e8adb135e29c45588a6515120a6434b81a50fa21f3c3388463050225e461c8583011e08921bdc4fb0986131c6238ae114e22e3446a8ab115b2197c4d78d0115b60dec6028c2508d52ba63b98ae9190e33ba623c4c1096e131426384c315ba2afc5714ae9898a130425b84c3098e2afc5714a0d89f6130c2638ae911aa311c5708a71180a2b64506846b09863092574c4c1096e131426384c315ba2afc5714a3b9c222b7456d8dfb0dde28ea49dcad9131624ea4c2c98512da107247ac7150df223d2440c591110111ae56a846b15d134461f9861b0b05342e2f182c69a1326144b6841e9a0f0acc1494881900a26c444047fd900a2202314c6290ff9336630f8cd89a0b14ec0694b6f96de2b72680ca23107a286a67fcce911b12b2e7088add1c0a3864565465f91a2197a2edc13f0bb5161630a858499fb203447e4cfb980a2d4a3a4c80511f907c60f883de838b1d243a88236837b07140de4ce595aa2b746728cf7836223da67ac12f043d33ce402888299e327242a88a6299df2b6456a87e719c92b2656a87e7159109c66ad82711ab933b62d487a70bb22dde5bb86aa99d72fcc673c99912c12ea62eb82d317520872672cad515ba267c56c85e50d4e05e45b7c59116dd04a60978128996705542d0815302ba1cf20aac15502c21cf2655ca031412296a627caaf16eb214c5ba4b6f95ba2b642f2899f02fe18ca3c2c7eb0fe10f7e56e83df16de1e12615ce591cd51d663ac8584916722f411b40d395b6300c577877901a6109a3bdcadb00621dec1b583588ff7178c45940f18ff613ca06cc35506b203640784b8d8e322b6246cccab189e2e32434ccb310d10d166278cab06891fc646c87f0857b32ac6278c2b057916066278cab0b0120b646c882c89fb236427e462d91b2313c6558c2b0c591fae6278cab0fd51b6e6278cab0db510966278cab084918de46c8cab189e30ac31b42b9989e0ae2305cc4f1956182a59ecc4f19562cf259dcc4f19562cea18bcc4f062d045662781148a3f32ac28f43739956313c1b9481199562042005ccab001634c46a2448f9966123a279ccb309e5338e46c8e4499c332ac6974cdf995634b266ec8d91c8d336e38c8a23156226bc41e84f6992b267c31946979636309456a45c98b922b6c64a87788b9325fc2e4869699b325fc46d465f90a6197a28ec51d0d59335e1fd89cc99ab09b41fa4c95930a32524f3c4550835183e487860e8f37300c4f347998f321e6a669c21b005300c40144cd1933e2a2a574cad518862b2232fc96d156e197c5744ccf956e197c3e54ac995aa194c4cf88df0bb50d3656d843711750c6665588d9189e0c643f88cb506991ff665987fd15912786259827713c1229e0a082510abe229c12241b7835e06dc2b54ccd82661e8c5d08b50999728943724cc991ba222a663c6eb17ed33162f2817f1155174e56c85e514661cf22e0c5d30b811f1e3e383069987052c29a4be794e62f9a5a6cb4d06a5330656d823506e20bb41ad4cbf90fa14da65eca23135e284265dcad5133628f265cc5fd15b932de0bf8c44996b383c1da8e1099672b8c7ab85551eb1236671d88d91c7932c66aa86d484eb2b6c1d38163172a1e22138c27504e208d2657c71f15b132b6468896d120132ae69181ed1a492c7e6a38d53163d32a621b841c994f048456e85e317a9314e4c08ada936f3be47408c52861f313c41b8ca5136e31841874ca5886e3202651c037072a2d22650c0370591327e2f28adc993b15fc2bb8a6292d73a144b54c9b96ba3bf242ac84f10aa087264cc3f9120922b60ba88ac9927167c6494c978fae0bf201ec03d15ad325601e86969927156c11a808b045132466ad82611ab9323e15f891299130afc0b8829f0aea0a4a643c57b184932161548ade9907115420f4c8188aa108a5eacbd5139931fe1e4841a98fb313c56a8c7715fe0c5a125c55b049531ee627830f136d31d669e8d4f188131ce2f2899f115d31c659c8e1c98df25fc30f88fa92d72f5c4b54c6d908a212c10e4c6b95c2288c39c475f8eba1d7c10e426b86e209ac575430f861e045457f8c7898d3023c04688fe98cf0fcc484890f1531319650b8b99142903ce37e80f30b05317e2bb8c0098bb1c8416d4c5b826615aa216c44f085a107a601c42b1805316671285cb1c4d315e1838d651af131560f585770511314e4ec8ee487ff0a641ff4b85970a2962625c96d1895314615f8c4d83be0a42625c61f120d0c1e615830685fb30ac17e431198560c42411cc2b10450b7e61582de863330ac18c47eb98561faa1a6cc2b06992e165c28a62985f299c54a4b758caa2dd2512ca25185e2b6a624ca33058a286a4afc95f0839311e41e8adb077610bc2f64c4595ba266c455453d8a7a1e7219cca3306712d2e4738b4a94bb29dc46a8a5c8c33387c30c440391ba100a4ffc6530fa21f2a47bc12b024a2b642f28c0891eb) (ReplayFast.packedGroup 6 0xd2c6a1845d1e163be477289d91d0239ac72b8d591c32380c6938c7504ba351c6b28d6d150228d4569861f087223f44028ad315b21d5c30982c5179617c42ef8cb30b9a33ea670c57700521154666c3f50d0110e656d8439199a34225a5caaf17f22d2a66fc9c9119a348266ec54b0bb21cf2668c2bf00520fbc43e4ccd86ca346a62fc2990aee0a22616c3c5150d2ea632d811f1751122e4b6848a904707ac62f432f92ee30b2007c011001e0cba1a3c823068d0b7e16f8346904b208c412448f85be20921a1c48f06850c562478314905b33744164ca799ba3972651ccdd1cb50b361668ce0862335fc1884c4f9a32337a41dcd3515a5082e41d820a97172ac45c546e7986a1b9a2cdc2ad0b3507860f08d6091a7237462747fd91a61ff2644cca315b530ce0fc8c88984b334456e4bfb823e329a4afc57f12bd2f1e2bd8c2496872fec56a43b182460ec247ac011178d217e3328b428eb30cb442f47338fb21cca21ac4dd08691d5e3ab88f48c27184c3ac4c1f999a2b8213ac15b04e92d965128c3293a323844e8477b96ca2b5209ac13302690bde18282f682a3054460f46db82de1dea014c16f00510bf636d82fc92d739bc4b540fd83f23632022cad501fa01126adc0810f6904666468c8b1ab604626e2c1331b61370e1dd8433128d36ee14c88410e61302e6dd8c0a9b833a147318e6e8b2b02142ca41fd83fa07fc5854983931e2ee2424c98310912cf659e82fc9b7f0c7c21b8ca516b6320a1acc35915a51cce4c187328b930e5c68d406584820194124448b8872122c68443598b920d626decd650f8d362e6c58c749b77026c30643a98752156a6dcc55b044536de7318e6a9b6b1754099822099db2b5409f8cec8b030eec17243078b020c1a6d9c1f9057e1a6a6d8cae1144620342b547898f122e5439d4c4d853231326d7c59f0a8202e26d6c6590cba08726d5c433077e251a53dc99914f536a656d8705183a27226d3c62f0c9936960ef8c8e9b4725e42c14b7795aa16a45bb85aa9b4329dc5578a650ece1d946c98ceb15a9367e28f86448b4f0c7c2d34d9d82de0fd26cdc439088a160a100c3c7078a21041004d999502312a3ebc2bf03f2244a36dc6db04ae1f5a6cbcc3514b914b65578847133214b26c9c5771b25344e2ec85929133064c44c4ceb92da195467549c19382344a6cacd750fe9364e0fc8c8e9b2318d42764c139826337a671ce3119c5363e5698039053e03126c6c8410e59362e6bb8d649adf10dc1af48439ade210a6c4c42f08452cbe10d81f5165d361e1b8835e950b2c2c5424d358b5217c42d04a3b947634d26c2c09d09cd360e1b88d1a8df32b643f686f89ae711ec4208202945326bc514470b8a3e35cc68744f38a161174247870b068613cc16a4d81900e22c43c44d7d84fe29426bbc6e31a8d35ce6748d7315ad35766bb82fc9ab700146114c0383561b66099856a84cf2104144426598c22b4c6748ad518ee2bfc46c425d95b60c7c12e82671afa300a130cd5b1aba1e9413282610db135f66ad8d5d04ca09841b84b83942e2e0c5094d7b90a6284a6bcc4f91df90a5614a8292918338944608e26875b22f41d682fd1a5a35de6a487d69aeb37ec56d8add1c221bbc57448b39c4a389c46288b2967f0c7c56e43b599c60ed459f4aa39c3235621ffc2bf07fd23de12b8d64906f2ac427d89af0e1a1c6456c46f98df223da105c99b15462f7a025c83718f6012c63041f1841607c2561c1eb05110cde19b8ac29ae7147c46c81a71a1935be4dd846f0b0a0b626b6cd330c8930fe6be83108ac33c142598f06886b158421a8c3e93932b6c01c89c8914f30dc4534d179a2e337a509ca131742283a6b5c5af058a285a60eca25183a285a547c38f151d358e15f8290903f26bc40f4d61825e2cba6afc5011a1d35667178ce29aaf29dc3b38a5a9aa300e45b14b83865a28944e443a9875230e23bdcadb06461dea59ac22f04512c8672b8e6a942b28545c18a1884872cd4121422384462c841124d4d8a3e34f2601cc031a35352e3f38bce9a93147c36b4d4588ba350e38584f29a73381470c4cc39986091269bce2f1a6b338c72b439d9c4a0e747134acb9596338a67eca7119f934c64068c6a9a5f13745774d2d9a1a343c0ea8277038934ae7358b549a5329c45324d279af20c1a692c23506e20c6a691cc6115a62b5463b8aff0db500de01b80d89a4328946324403986a100a68dcd1b15b5016e02a805a9a3f2b6c18f8c0315d60d6a3cdcadb063e1e6a61fc2ab187d347651d8ce29a371de4584835a9a2b14ec575460b8c160bf2689c9c31209315614c8c549a03203453889e4898b0de456984c5069a2b5a677cf0513c23c1a643c20d120929fe14d873094f725a44238960919329fc53d8af0833b10dc5118a8111921bec30b8c6d0339311e10e88898c6a22223f5c7eb06321fc45c6c6ef1bf12dbe56a8ad915ba2dbc2f2899f18752c163758c6c95d31f943f84abb83a207344824a0d92562c524e4cadb086e0d52490caaf0805232e4238a1a8d2f2b6456e8ad50bca2dec4cf86970c9e18ca34bc62f0b250de61bc8ad68caf18dc370834e89d3026411a44e19c4a232c71342db8df20b6a260c99f124111ae4958b0486f707b43b6829905110de61bc84c3098e0a64145437995c226bc558837b06f2196c32b88d51116)))) (q (q (q (ReplayFast.packedGroup 6 0x13ec14c864b107a2b74500832d053207e44068a2312260a2c1f7895b14e223d462d88410bd6023c1f18cfc8c9717b414446198bda0a2a2fdc8f107e517b665784ac8bd72cd43bf450b863e2e9a06fc0df15dd12764d887fc88bb250c56c4059806e016455840d3822a18ea02ccadb01a610dc56b803909f615dc02c845d1b262b5a22ec1eb15ba2b544cf829f0406244c1f78caf05862b642fc893b0bca30942e688ab102e0fcc153817f030218bc34b864d1846031222cce1d06d738cc651436587ea2f92109c3bb085e1072069c1eb15a60d941b580d315c62b6c01b857715ae2ac456e8ad5133e13ec668829915b21794109847b15860fbc420891314e20b0c23f809d0c5e1bfc3bf88ab180a023c2f685e9181e24343c1421395aa2b7414c8ad90bca33442a8899f09f629c42538c0507de29345578a4b04260c943ca8305093a28ac48b8783013a11642f4421395aa0a6456c85e512260a2434082c31082139c29a809d02960914109877e88b30b0c12043ef878a0f1c133436b95a60d940698add0d822b621b2c0370aee2ac46478ad686b3026c3bf40ff9dce3be4788863d0a160c5454e834a81a700dc5588ad70aee2b8c06989130566154456d831f09ca13d421a8299199a07841448b0902de347c29d869c806f00dc07f883684cb00e421b80c2806f2b5c57184fb006e03fc4118caf0e1a284c4df89b3065a20f46368add049a30b442040ff806e13ec56b8adb007203fc4d78b830e322b6212ac541011a089202ccadb086e0162100cc970c8503fe01b84fb15ae26bc4118caf1b522b6202cc31f1a360d941b584270082080201bcae30aee2b5c01b883709f607ac14c805903d603fc6578c5e81ff07ac27d870d142626fc4d9832d185a31b4126884118bd016656e883d142632bc144403795a62b8c2bb8ad701fe00dc4d784fb01fe2b8c56e8ad90e322b5c56d8c1d09ca13d45388b4f0aa215dc21a81eb0c32016424a851708fa2c641228ad506b21b6c36a8b9e80b32b8c56e8ad9135e13ec07f871915ae30745388b4f0aee095456d831f185a13d427284350c322b640f585510db60a640f0869d04360d6429d879b0566157c14983e100b2025c44c425595ba2b8c07f8a71135e2d3c27d8ad715b21c6460e81eb0aee17ac56a40d994e223f201bc0370e322b6201bca71135e2d3c27d8a13183a285c196885715b209945388b8b15122a0c50e8a210bf6079456d84350cbe154401b852508f6125423e8b190d020954127845901b200c410d82bf07dd00de32f81e515b610d42a8829903c20afc396816f07ea1a74340853b08b211746dd82ff0f2a127458c864b006e156a2fdcad50ca61f9c4cf85e517750ebe2fd83ae8c330954127879a8bd72b6c18f8c2d0aa21b6c0f08dbb07ea1a7422ec09b0efe084c5db426590a233ca07fc9af14e22b6c56984fb15c615dc56b81eb0532317456e8c8f15aa2dd46688a13142e03fc1968a21143a149423d8ac31082244c2c086810bda2b64161850909ce17944ce85cd013a152c66f877e81ff1b846fd8d7119d20b3c1668c6118f6190456b857719f218ec6278d4109f62b4c62e8add18aa2c7c61f8b390016204c2478e0f1c3a209c6a381eb191e099463a8d271c0618644168ae30aa2129c7268ca310622b545ba8e8d04ae3c5c5098c1d065a33846748c6118f6190431d8c4f04ca31d46938e031c321b841d280ff0bd635646868e571a463b747388c9705d63a143f28bd70fe22d743fa88591d0227647728eff1e1e18f4285834305aa350c22e8f0b1de23be2670cccd0582244a66fc08f181d334614c81eb195e0a22666c1e10aa22b6c21a829903d6244c14582b302de0fd4682869c98ab26bc5388a8d14ca1dbc3b88591142632bc62a4c5d83d613ec571857715ae13d427280d3053215440f0828b195e05bc60e8adb086a07ac34e89130a760acc3cd43598fce1c6456d831f15a6194c3e8861f111227fc1ac875d0db60d946758ccc91332264114476993661da437486f518b923163aa89fe8f4b356467188c50fca1e9464b46c195aa17943f686c0996705ac6ce4aed9dce3be4788863d0a160d0c16a8a9d9a8611747868edd101d293e6fc888091ef34cc69d864511ed28d67388e8483b334340ec8d0e9103190c6ac8ce30d9a38443f244f39e1613ca434cd33084a095c64b43af8da21e321d4c92b123d09ae61c83af075109a6135826915d51d5e010872181321572169c72111020b4a36ac05910f9198e0a1812d16a5184e6af8d0c83c305ac0f044939e0a2d1c7834487951a2a7221cc3c1071a086a16bcd0d038a343a12ec4f910d1034e7788ce9059e2b8c67c8d0309ca13d43708f1715b61bbc6fd8d71059a002c56b848708fa3c145708edd04ba2b8c570847b092612544df8ad909ca13d451a8adb15ae2abc28b85250a4229c418f8cdf12262b4c069852112260b0c5578ae1137e2bb46d08cd1149e2b5433189990caa33ac46f87a7024204ac3738c67046e202c6cc40d3853210d4561871f10820b5c60e8b4b0566034c12a824500b2089212ece8d063e15dc2c089131c9a0b0c6708ad518ee045431d8c4f1a82204c2478e6304ba15dc65483c71ae509761328d3d1aaa1b5461f8b39105213f441782eb0a4a213420d837d1c2238747198ca31cde3a145eb8b5d1dfa3c3c31e850b062a) (ReplayFast.packedGroup 6 0x2cf61668ce9059d061e0b981868ebb1d745c147c7886e2cf2183c3070f8d0e7e18f839e934b25fc4d24b3b91a233aa449c4751afd0dce59d8372856b0ad456e43a7874e2b6a448c89111250fbe5ad83ee890f239c243412382462ea2379c7610de5261e19a8cde851f261c14744d18642134252bca5715a509961328ad294031d5450048c58fc62312331c1450cc52e7626c8c1c878729845ce8a5a83ff0f0c0ff4b7d96fa2b520f1c1e31ab526ae19d8c1688f711ec4d5488991ae222222dc43d08b52dfe5bf8adc9b43007400c81d49b3b008c00f81d490ef37ec43b8df8911b00e44464c2f8076030a5f3c9af1a6101261c58049070129f65708a4f935e2f9a390cc3718aa1c8433f493185d20bc447e8a70853b293c56d41a5853a06922c3c2e905e2161a1b0c93106c129b65368c2e94f329e453e8af0925f13ec50b4507925e264428346f395622caa0d5c6f30dd21c0a027c04f035518a67858f430c5117a656a847f0c5e17a26cccae309522c9c25247f18af61fc24cec7e91339362e26b8bfc9aff15cc2a8893a9afb2b542d482370c5e1aa26bbc299191202e22dacad50bbe19942da4d738af625ba01ec03d06ad0e1657583849adf00ec06445658aca1e7266bcadd1466335a5b5cb6b0d61131646884c49adb079461c8226990310cc640459d83da1d842ce4d6594462b5c01c8ada82071a9c08186b29ac32b5c26c8a9c9abf2c4410d4d559566239c6a8cbe517462c1a0ffc08303fd09767a1825c9a872ac458d408b86e209a404582229a6b077c14c859e9a63288c2dd4095812a127a603c29b0a8207ac603493983d615040524933926624e45784b9195b62b745c8838f0d3d0bfe17682fe9a4326542304b459d0627621d9c2f306bd0eae3b08b4484d70944129826b07560ecc11a4d1f95ba30dc68cc23506e20c045864ca195b6136400c801b19410e661cc8c389a0b023c0524a9191ba2a4264cc671193133d6154855b00d604c429c4ced95a6111453a44b59a762c7c6aa84b499cf0cb442384fe981b0b444cc84209303260460646f582421bd2670cd3115c1337e196831f197a2b6a1b9cc7b0c7e340c68b8d3d06e6362c3e34cd188662e9a667c97f0db5333636a888682fb05f40c88b14967b2604219815e934f1bac4d34307884a0c1a563cd47167910f621e8ac6996f112c5578a5a83ab075456b4c75843616940a3824898df1db452c4c5f86e22d225ddc1ed0ec2080a296c97111ce14b2147c7d514da0a3a348c691177523de14d81df15e918b66998d4704ae18b23e3cc7b0c7e340c68b863b0a3e23dc699842504ae1f1a62ec4d91581315600c801b003a19fa623c2d108aa237a1d8cc6d07620872616c8ad09b2133a614ca71110a296a38dc8d119cd153e229854f0e3506962a381a48d4b121452d46a395a60aa4132469d89fa20ba268c4d107261a7a1cfc43707ea2e9a134c38f072a09a21cecc8d0bd61a94351893684df156c1cf8c3884d309bc13442b59ab21a741ce82b504e2325a282ca770a092fae180823480d7156c035823496fb1aa45be859297cb1db45f541178ab6045c61c40b7819e02da5efc9af0ad512ae25884ab15dd14be33489990a5d02de05b84a08a5f14bc5ef42a595de30e4152822497b70f544b74bbd84b22baa5ddc7a115e109ce1f48c4684df09cc137823480df01bc78241f383e616325cfc453083d02fe05b80bf061901ae043806a973715ac28a88fc95a334ec5688d2681eb2b5407d80f4972302dc05f8b0c97072a043758bbd0c3e1f440a583eb04910c466b2831088b32ce422c46f58dea1ba461447c58f8a1f245074a57807210dc0624a5394ae294c5074b79973631ba5a9ce33105928a641e8a288dc7325c3718868966b28942b54b058d9a37ea54ecd5115ad1cde5ed8736911f20344474a7b94a209dc2c5449b95b625fc2e1849a9497206461249a5934a2d4a50ccadd1c221bbc5514a0d87e61d3c3384a018fc21c644a149ab866230b24d2c8070df9256e50c84ad0e3a0b62385c9ab16f10d0e56a8c770e150b561a182d4923724745c8891a92871f4466744c5956e19a453d4037806e13141bc8ad29277079425344c5898a2b8a183c7c71aee0c1a48bc5e502fd23e601c8d6e898b00dc2758577098a2b7456b87f115b2336a47ac61d141923c62e882a71629057e4f2815f1209184649586111629226609e8cec91033a041b047fd95ba2b6456a87e7133632da3f8c17118211ed65ec8e1c8f373a0c1b047959afa162a0ffc1ff0f691d1e56e83fb12e617744e6474582e2208a381c717134907460e882368a6332342988c8a8db7186c49589068dab05b467a469d9c222b7470288811c3237e43778d58874f2b4c2e383a70b41131626280368c97017409c434d814608d21a5cadb06520d3218ac31506950eb66fd8adb1ab2338c7128e27075a1f9202cc61511f900de02c8037106d18660aa82368bdb071c35745eb991a308c645446b8e8a1d1c57843e3972211aa01bc059101a288c01b84fb15c615dc56b81f907c60a7c6088b03122618640b783ef065a20f44238a0112b620d45388add0df61c0c47a808f0436093463685eb0dd623e22f5cc5b0bd50f8e56b857715c600dc02c8d9315aa288c27d8ad307c617b4569880d1402288c2718b0517ed17b614c85ed15850f8e4bf81f91446)) (q (ReplayFast.packedGroup 6 0x36ea072cab1119a1a4c34487ad14662b7422a8ae1130e13fc67e40dd851a039456b85d70dfe33f457040158d1e2b6406e8adb002e00443338c13022a31dc63d8c610cea1a4c34480150f561ec42e18add08aa0cc436e8cfd15c1005656c80dd15b6005c00880150cce304c08a8c7718f631843498689055a24845fa88a501ba2b6c5118ae0914b2b8467e89af106a0efc2bf8c811971170e594883d0b8622925facadb065a0cc456e8a33095a288c57049218e3e314206ec667182631ec63086930d120b3c06e8920977f26bc2fe49218b0e0c9463d8c61086e045463b82ad15ae2b641a589c915c2137c4d78921064a005c0088c7b18c215fc41a858319f2249c4958dec924324842bb8731111607b43d582bf0521248600b801107ee107c64180ef15ba17f45fa888a8e63063c67c8d0d1bcd03761928c1318f6318421b80170022199c08a8c77055a1cc404686dd01ba033401c8ad68e63304c63d8c610d261a2467e8ae08ccf2abc33389af15c1161e2c38ae08d1f304c08a8c77178e2b5a333c8e71332304c63d8c610d1e2b64333811518ee19d434982cf055a2584196885310b6211c56e8adb086e2b5c19b80390e622b7463d8c61022a31dc15684170aee33e46818d171b42367456d8ad700720cdc21b82bf03c6248461e8cc092432b5c4208bbf19fe1a92398c7310fa230d46c989208e63077c47b873102d633e41cf8d030d4a345c2dc8d0d1b423674035818f0dbd30f607d8c3c8ccf1c7442e86668c0b181447e4dfd95b600e426c843706521b7a6fbc171051537d625a8c3e8e7f071c0df873e9be71aec4c986a884cf0a641334d4b9a962b626f8c43d128d33fe5388ae0998f006401080b896d733fc36b49338f9e1f5457843d987b20f5c11044bd865a289425e85ba9053012411a4563998e2b8229ec9331ced0a86150856309ba14f2413c827105232d470e49cf939e2daa51eca3d15a937be63d863a8d67267c3594ded85ae379a6c0cd8115b509ce444859104e525ce56e883d12e537ae55b8b9e988331046934967865a20f4423896715b937a64688b729bcf340c68b4de591aa33c20d5c121024a04ac3b981aa9bc72b6c5698039088a33b45b04d5b920a26046ad4c81939e32025acc08f16b1378615982c115dd07760ee8ad69bbf077c14d828c88c323fc58a860484e72b744cf846104e53776429884717e62b7456d826d0782086a3d2c6430f4935ee5198d7a93b7354c6b449d793ae276c57847ef8fbe1fbc5784b9f908e34c25a6ca2316992a8e56e8e0f0d9a2a8a3d2cb9f0f49192656a87ed0c91376e53889d4938f3434687874d0ea62bc23b5c76b15c10b6e4e382da97fb28cc4de460b9a66095c30545db825a04f42ed4a618eda29825a8c44317f9232e5708a7119c11f7651188ca8ed704cc5a88ba30ed51f363e687dc9bb30ba41ad4b4d9aca28945a68ada9baf289426c8c64954b2b6c2cf84d919422a3c11a4849954a1f544244631846e1e643188796969b2d346e54dd585e2346a6dac3d91b6937361b883010619015e30d80569b8b089411485b91b891eb63d687b10e19360e56d81311b0529061c78a409b9728946b283549b4f31b45f34d8b945a28746324d7790a635da690cad50d762644356491192222b52635c2f31a3524ce4998e78979f0e3c1ca80b894d729ac54189ac8ffb2b7456c85e50ff926f65e78ad8919f23b446745c3937a0b6423488ce80af1ad44958da6809f170c5f8403f807e0e2402b804e8fbb1f741714b4395aa0b4431c8b42984311d46e7461998861862385cad50fce19a43854c1d95b613641908c8882c705fc1898163046d2ee64238cbc973f32d46ac48bd9c32356445e8e2694830bcc1ad46e595ae2b6c0188c1d16c21b92224c4491b1522a62598c6a911b223456b48a195aa17942e8460585d20d2a2a7c2c109e2153a080c05301a21814080482195aa17944cf87ed0c72164a3cec31f173d100e42d885d0805040608080de8cdb348456e42a385461e7232dc16f1821129e4d78dca890724f45dc40d582e2035411c866d0cca2b5432d8ad3053e15ec396848303ee221c41a40d581aa19a45e38ad481ab129c3e087c91baa20844508ad3053e15ec0b8824d0cc22b5424188871842035441a48a19b9a2b82410cdd515a60a7c2bd84a715c61f043e4817114fe22a445086d503be2b541df883515c21984443888514820f0a06ac02d153603544104dd58ca62f1c56a44a795c615d40fc8551094d374e6198ad49ba311a45a74dcf89b20c8455f4939811a24e2614c8d5185137364428dcb94e60f0a616c329185937261948ca8894f11d42534dc791ba30a26d4cadb09b200e436f4d7f97022b626bbcab71149356e47f86fd011e030a573c09d0c720912457cae7046913de42984f68baf210410142c78bae0b1a121cd9d076d09061218240807b2b6c3cf88af058e0e5c01e48bd9ab21e9445e8e24977f0a6c0f48290966323dc5988b2c87c718c44958a8d11aa0f8c5df4609935e1822694ca8d19a11276428849c99a323544d78d28966f0a6459b4b6b877633423c5cadb16d61e2a675c1df05362b7a2aac55515c5337e60782e906a9307656b80310145305e096814307e6235447f4ab5828a050c55a85eb15a92ea656a8655133213b25c1c1a903222df245bc21d0bbe22da5adcd351aed) (ReplayFast.packedGroup 6 0x4cc33c42df8e322ac45958265011e2b845f38a230a8621b44258563182a233c10e40dd9ae20b7c61f80dd03be1acc570875b086e29cc54b88ef128e15fc25346b3853e0fbc2bb89468cf31d8401c831f086e2ac45958a7506e223e417480968c7700546fd8add0a3e336c570451f95ae0c8c00a8dfb0fe220f428f857f1a622b8228fc1df15ae1fc4466840b15c1120656b8343853e37da191c9af15c10c3e61f82de83b737d416f404b864600546fd804b182631ec63181150a5a31e2025c2bf0646304c0258ce9059e2b5c14f80151bf6076c0ef829115ea33e438f816f02d61cc42bf8d031a2e34346ce8a0b13960d0c382870d061e19e2205ca330bdd0d0e4d78ae08647012c6b88ce9059e0b3456b834505be30fc06e8d93178503766a08b1e80971d8456b80151bf6012c55880dd15c20c8c619848086471c645dc40dd95ba2ac46df8437063e115421188ef14f9012e00a8dfb19b62b8200acce9059e0b343598ce9059e0b34191848f104a35c400a804b0646123c4128d7115b210dc558875515ae0a7c67482cf059a00e438c840b1826350406e8cb119f218ec1a1851f187a184c1f140159a6634fc25a8ad91826045463d8c7918c60054329876d1a851ace359848f104a1b7458f8d7119d20b3c1668d4115b2304c08a8c7b18f2318c37946dd9a6634fc37146098e3235ea191cce9059e0b34005804b068a204c56c8c131a7e04546998c7918ee1fb436e832311ee1c7c5fe87930afe15dc3048ae08dbb045463c8c7b18c61d545588b2a8d37351c12b88148c632ff456c45a7822a18fa205c11518f631e44628c6281bb350469e8cb0809733a416782cd00161b743c48ad919d21b7416782cd04ae1a6c1a28d41104a35a467c86dd15ba33a40258761063e10dc6588d531a8e102c5588343194a23bc06e440b8fc21d8418f85a7083e107456a8c7705a223bc08a8a8d0c72304c31d891d081634f428f82d71a1e282c4e58b830e5218c23c4cd331a7e204c41284b51826045463d8c7918c600543298ab10dc61db458d8ad88dc7351c12b89da8d37304c08a8c7b18f21bcc631434395aa31dc595811518c6304c31d83431a79012e36e8ce9059e0b3437186dd19d20b3c166878915ba1b7402587ab05362b740f582bf0d351eae6aa8ae08f13351c3598257104a35a46a98d3f1a8234cc6098c7b18c6045463c8ab30ec22cac56c46e398ee045460983451a82209425a8cb1163e34cc69e8ad918ee04545008c63068618ec67c408981f60224066469b8aee1a6c1cf816b15ad1b7667482cf059a002c56e804b1ae2123c1a286b31026304c69f811518f634cc63c8c7718c60a6c19188f7063e2b5c0b5873115b233e46818d171a1a367450589cb061e364c55c8039053610dc61e8b611652237453b8842861f00e463d8c63022a31dc1878437077e30f45b088ef12fe1412359cd470016095c40a4565813a1af45d44345801635044094323857e1352025c3230aca123c67c8ad91ae2209459e8437005e2b5c19b816f15aa31dc0258c131a8212d458f8cb11a6634f43598c1b068a2ad4309851f19d218ea359c75515622caa2b2cad706462cf400588131a82004400688410ac90e0e195838288cf0a6423346a985fa35d22a9c29f04c910962128552870710cc1928039070516561de85948d3319ac62980c68d2b10dc194841e8aa71b8c56345238846148c20f45218a42149420e41f78f122b6a04bcae114462fda03fc07f012e0ef40fb877e8613154c18440f595aa0afc07a469385d220341a5434d95ae0bcc26c834c8d1f2b542ef87e712211a2656d85c704ea1a522eacd0d1a1e3684677875115b10ed650c83b51ab1071e0e081c70ba9057e0e1815e85cb004c00683bf05c915ce2a085378ae611d429b46839ab2338c65a87e4889b10dc5d342b1889a0ac45e6467589ea0c22324c56318d9168656985a102a61aa22dfcad5133219222c2c7710b09159656b804b18250aae2a382ab08621592267c3290ae6133a240cab319910b1e2df82c68253120409446679b222b52302c57b1801165e04685968b872a342378a588b431a642d0435983ea0d622d2ce1115ba209c4158b8d1671166e196831f1a622b6a054c0a903410e6e1cd83988663164452542ad97e22b6a00ac01511a9017e0f4858c802b199c6098c7b18c20b3c00a805f15ae2b6467c8d031a2e1fc46868ad7022a31dc63d8c610cea1a0c3498689055a1f443f38ae101ca10cc046833108aa0cd44d586dd0daa2b8a198cadd066218bc30980fb04a6033401681970b4a08a2198c5e50d6503b656e82d1066a107a072ccfd14e2181202fc05f03be0054609811518ee31ec63082cf055a2b5c56c8cf91a06345c0728a0b139631ec63086930d120fcc2c18ae081cb0afc072816f0521039615f829102d621041df8a4280bf017c3d58ae10ffd03762bb857f1aa22b8202fcad901ba017c6098c7b18c2005456d8437147e039202fc2ad059e304c08a8c7718f63184333801501ba2b6c21b805f15ae19d42d38add19f2340c68b8dbb0bca1f9c040859b01f6267c309862f020503963338c13022a31dc63d8c61083e03b456b804103d1036e21b831f1905017e14680db01de2b5c34085d70072017c06640dd802a199c609811518ee31ec63086930d120ab40ef80dd16522b5c07282d9049a))) (q (q (ReplayFast.packedGroup 6 0xd22457cef11e223be44574ca5906228d41a08ca4994721346514c7390d631ca663c85905a933064188a3516b927a64f48700959f21ac567496b92d603c265cc0f10629329e7078add10562c143aa4813906639ac1758813194b21345eb8ca390d6326c639c2d51e1e2162207c17f081d2d761758bd7109a326c4358f0f159f0c5442cc63d01e10d267408348901f203c78644f989f2216255ac4f91dfd2a3e5ae8858950b39c474348339cde20ca409ce6f1d0d1ace35988128017002c40948119022204a435cf4310d503c67a180f086470c8c56c48d9801a2a121ccc92507310e0e1c18ad2911f211c44744878eb6121a1cdcab515a909be1cd826e8b1304ac2c44645951e2b520d3c1a715a90cee19d88d8855719e432241ef89ae0aaa094c1ef0251048e42b8122948b2b3c5dc46798c8219e23bbc3bd1489015e3bb8056914728cc63947938386228a3c8c7930f22246a640c4fd10612ef656d8df917790ece1c783b298772b544cc8c3a98f7090c72c4c6b863e362262ccadb085e31aa629c9f3021e124a34dc00b0d35313e3e98af093bb01bc45982e113b92ef67018aa292cb2ef41b845439362150a3f2c7ad12ca1f92369cc8d0da6322a609c06f11662bc25fec7191466284a5dcce0f15ba1ed45dc4bf59996300a1dace051c320ed25f8cb050f091f363b087cc97b3008c01087f6979b04b409e858a977f05140a4858a9777006400d87f68c2f0fcc30b4bb986d62c1441c4b398ec22ce25cccce91bdd0566442815e82a705640a9873a97072ac45df49dd9e0a3c1c0378af713ba1afa447ca2312d2223a5bfc80b1ab5235e6ce81188c2f185c46b8b1496f32a1443e4b5f956e2cea5a1ca7711aa241a4b8c9711be11e9664b87a51cad2cf63418e5696732ac425347379a8e1cda583cd590fc9141646a850495a30dac6fc8c70890f29cc2434acf8f6a1ff241cce0310712b1e45b83f68e6f353439b4ab99a9a367a321c6430d05263613f87f690731e244c644598dde11623abc0190ead13a641c84e8897326fc25c8a250bf9090e3448c971bf62b6c57482430631082627d84eb04112ad63f38a3c919f209c4674a8f904e069a53ec8d514c9069e67c8ad918ee2b4c6308aff0572069a528c3bb085e142a527cd4704ae3572457c8af1dc91ff61b58acf0ff9283e12b8ad08e6f353c2a6c25718ad15262a6854915dd1a661da829c8cd72b4c33580cb0d3200ec39b42ad98da0ab2104c209141d1cc670187309497015429a4a43887a10bc47e4a419c0a190a252cae309422d7c25245378a9214ec29b4a0194822b6a2a9c55315a5200e3448d49020a184a274c8031105092e274824a86472b542f28323147927fe56a86530b55276e4bf8cfc834f35346878d0d15aa31dc0d388ce91673c144ee8f06899f1364267458b8b1622cc56d86ef15b91fde5288c590fed27664758b0693732d4c4b287e08a27144c28c841a935733a432040eb81d60e02413ccf9104d26361b587fd12cb32d470c404595aa1154022492182e20a64149405991c6016247cc2c30fce0a1a46cc1850055233e6748678918b2b4c21985588c8319046278cf91bdd22de45b832b07ea2c2c18f8add03fa10dc56b80390b1a02040f182a9013a2b5446287e715b1231656a80c3019a194c35e8480916f2b6456b81fd0aee233418f8add14660cac1fa843717de2c2c126832d1b26244c56a82c3184a17945bf8633039e173431785e90b26308c569829f14ad22be4ec86e11d01229656a8c7715fe0ae243bc98d12ca2582235cae309d636621d4c62f07510e8e54088fe873324a42358a0c84df09bc1d1855a84df0e6413742bb8dae2c7a123c2bb04b60264123486d9b3a29ea421c55103ca15ca416cd4704ae353c18842df95aa19a416f4115822a313c67c80d2904f169c6818c4f19d2034a40ac80d15022de466c41db9022076a187c6b30dae204c58f830e8ffb38d465147e59c6a329a3f0ce3510591eb67198ca68f572f64413478997b2387a3aacb39104d1cc659c8e1e8e53359c69346f5967a34fa36ecb3d1a81002e59e800a859b0b3469f46d7859a3502359c2cd0015191646c86448d13236436b467991b234f2320cc7b0c8118fe63d863e822b0454320463b87ae36d20cec433033916c64578adc8a5f2acc297459b8d122b4a1acc00d06b10dce60a88b6860f0dcc18345898ede1bd22c2cdf315a9113619a859a82db0c7c226412982da04a228fc01f198d14765118dca89ef2a3c56d44d188aa2d0a201cb99080511261578448856b0ad468e41238242048a240c51d15a9110e02a82c301d60c4a1a6c8e30b090a8622182a0835726e40d5434589a22b6a191c17f0c310b7e3fe8ad483471af4066404b80962b6206ecab1149d012e0258ad5002a0c8c06e8aaf05be037400a8dfb064613dc0258ad7053e00e41a68445068a03745578ad502e213642d880a309022eec3f38719034513de5578b9f15c10b7e56e82df0e32147a1a6c0dd002a37ec56b843700720a7c311858915c10d1606e80151bf60c8c2bd8aaf173e2b8216fcdfb108e2b7427b85e5133628cc43b878083b7204c0ed41a386422b5c26c89ff1b1e29d4028834d1b0d037631d84370646012c63b81150c7e0b3400a8dfb15ae304c1a280dd15ae0a7c56a876105be2b5c14f803915aa05c426c81a30146) (ReplayFast.packedGroup 6 0x2f1c5c18a1d14422c7433889790da207a2121c15513161cf43a7874b178e2e0c510899d141a260c23141e9917e263c3c640ff81d22b6456e8a3315a603fc56a86530fce339456c8ae1135e2b4c56e80e915621c6453880ff15aa28cc62185e50fce194c58d8a7d0faa2b8c0f48b83143a2b543f386530bca26744888a83152907a65388ab1135e2b4c56a865311aa0f0c5bb8893180903fe0748ab115b21c6456e8ad315c226bc07f87750ee619ec5e38ad681ff2b6466d8adb15621c644d7870514e228cc53e82bf11aa127432f83c30ffe200c56b8bc7166e284c0b7816b10ae0fd44c28cfb035619ec599860f01e503a607f8ad501d22b4c1a683e281ff2b5c0f4857f1b4903a656c8ad715a607a42bf8da501d21c7c5038715189a0b0c4e240e981d2393456c8d3315ae33e46308ad304861b4c0f483b70afe2b746d28c77057235c412b8d47135634ec6a78c571416293c7028aa31cae2f3431f82cd096a30fc5dc8aaf1d1a2b844d78f1703b6329c27e8e0f081637ec57487f5150a2f5c67486370cae2d1477386e1156a20c41b680fe848707a41db857f15c226bc56c8add14662b5c14c86cd15b22b5c56981e90afe3694121871f140e1c5462682c31389090e0748e4d15b234cc56b8cf918c22b4c0f483b70afe2b746d28ad515fe31dc15c8d7104ae351c4d58d3b1a9e315c6a08c971c0a2a8c72b85e50c7e0b3425a8c3f1772077c5578e8d153e2a9c57089af14663c5c53881db194e13f4707840b1bf633a412187f5150a2f5c37088d5180a267c4188b5506da15f413f89cb0b9a1f7c13586571a7d1b3656d85ef0e3e0a2a2becad5046e18bc5d9847e876f07a42be8ad702e20a64145437b8c2a23a20f4cae115ba2b6456983b70d9a26bc56b8d2903d21dc43b78b2306f51b361db8add15b22b4c3608bc715ad0ede5708a7101d22b7456c8ad30d9a28cc4d783b705860afc56a85e511aa301424e899f08fe18d41628c090bd219ec3c181b1122a33421dbc0e91c9a2b646998ad719f2318457086cd15ba28cc4d78ce91bde35c412b8d47135634ec6a78c57145237ec7018aa31cae2b6c5388ae31bca3c5c31f82cd096a30fc5dc81df03b6329c27e8e0f189a157c38f8d7b1d1a1b844188edd0df215dc7788ca5146e17541db8a4f15d2398c57646f998c218fc69982cd135612d46b88c3f04ae34ec6a78c5717722b6467c8def1bf6380c5518e570dc228d40ed8ca709fa20c45eb836d15a6369456a8c7715fe090c3fa8b551dca2ad407f834f1cc61fca366cad703be15ec3234659800635f227ccee509f10f8e56e8ad914661be42c887ed07c6325216dc3f3134903a656e8ad915a60b6c57080e9155e214c4ca849d1af6196416244e19dca2ad4698886b062a2be407843ad8a8215441dd8cbe84d729c47128e2711820edc27088c308c6275c0de89290f4103a61d682db15c22b6456e8a3301d215fc5148ad705322b6c21785710ad215fc4d78a3303be1654628871f10821c145ce82f10ef20d541358193162d03a656c8add05b62b844d78a3315ae0a640748adb0bde1c7c14543ad95ba318431f8d33059a26ac25a8d71187e383c16d8ae115b228cc6a9857f145237ec6388c7719f22b4c56a8aff057211a42bb88e1075a1b3412b8d4703b6329c5c98ce91d1a3c5c37088311dba398c7788e0f15ba26845eb836d1936219c43582d501e218f478788af146e31ec73542439bf6383c56e8cf904862b62470c9af15b228cc37c834d103e164447083389aa72b8416d8add15b22b4c56b82991aa62b5c14c89af15b228cc2f7871f03be0a226a9cadb03be0a2c277891302de05ac16183bf16161a046c286fe9a4f11bc54b4a6f94de2b6a16dcad70af605c416d4a6f907a29ba16cc2d90b85200e2bb82128c53318456988031a91043678786288217323464586e1021604344d08bd71a4d2bb64d08bd706da1fcc1a78e6b16aa2bb218ccaff06310eb67078dfb1c06386412b8d4715ba34cc1d68ad695db3b9c55a8ef11a622bb26a6c2571a8e34cc6308ad3149e325c401c9cb0d12200c0a286249a8333a43444d3f9dce2ad407f4d3d96aa2b3a639cb551dba2b3e7728ab51a6222bc56742438632272c1214aa39c1e386456e8aa3075907a63608bc703d1271634b8b6e89f32ad427c8c7289df10bc172841d0772099a234c54d19d20aaa16dc299051507a62bb857f135e2a340f487150e3a11a464e8a590b861dc44288883138a2e5a0f4c9af1466284c2fe885710a2170c237846905b60f0a074c0e9147e0c9448982670dfe0ef4071868081d310bc20f82e5083a0ee413381e91082079c46c80e909dd2fc67078add17e20c62662cad915ba331456a4d319de2219a07fcef101fd191e14c8646977b0bac5eb8bbc9a4f2b8c77889f31945179e56d80390bcd2ef664d8b5517791b7636e8b1e977b3c3c7728ef90c51216677c82d51e222162314ca8f0c510c262298571061112f63da8b9286a712f41a946598cb237a232ec65d1bd100265448008876b0ed45de4079813a01e2663c86b198d345e07882d49a070ba45a640ff90ce03fa279cc9b1e1e18f44188b5505d63b9427c8ef909e50b86170823699ff3c5c31e4c1984be259208dc11b089e3062220c39108820d7a671c927097d1b363d686cd0fc92e4e5a989b90d9b1b345c94ccb8fe6)) (q (ReplayFast.packedGroup 6 0x31dc5698ad515fe34cc4d58cf90d9a11a47018e190c7e200c24782cd096a30fc3aa8c710cae2b843238d470d9e09743f28c971dba15fc56d8e8d1bf21b8446a8a71101a333c41889d505d6162c5748e630bd9191e56d88d514e220346938845062f26bc56d8a71199e232c4ea83168bff013c57085ff02f623b444545ff95c2013c2cd8adb15b22f9c4258da7144626bc22881af1851166e2bd86468ae70dac41c8bd9177e34b439b429d9bf2318431f89ab0dae12d461f8c7115b638643f28d59053a324453d451f9a8e318463b867909a1126e15f8c4d0b2a2102202cb2909c6187c4bf8a7711aa0f0c5c28405186a18a4400890b16850a7614e83b7192d10c653983c30eca369a0d3cae1135e069c56d8ae115b210a42bd81a715a62b6c2b9852d15a910a65578b9e834f013c5708adb034e15fc2bd8ad917ce212c4228c35094d069e5718ad315b615cc56c81a715ba2b8456b8ad509c626bc2ff851e834f2b5c3238adb15c22b4c40a8ad915ae013c2b98ad509c62ca4778864902de05ac1df8d7118c218fc2cd89ab061e37e467c86dd187e1d546a381a71a9e310429e8e1118e2195c7018e19135e17fc78b8c771d1a3b74489894705820acc218842913e633a424d8e630df1192656b82990511126e6ac886d093514f64d784e90a7917fe5708a7314462ca455586e68bdb3b7472c81591cd62f5c56785c796aa1b8228fc83d0a3d166e5398bc111d62f2a2b9cc8f15ad13ce33884f28a7b0b142054205840a073428d4059825a016228fcad515ba267c2f28cd7116a01660a2857c809f01645698adb12fe235430f8ae117ba013c3e88adb15c22034569897f0c3e26d42cd83f2809f2b5c02c8ad311aa364c56a84e315b62b8440689af1446192456d897f15c22a044068a2311e6013c667879289e7232448044d19a9e310214acde1052a2bba24dcc6115a6356434c865f05f901662bb8058851f1c8c4258a1082b336dc54241539cc620ca02cc28f02a62b745698ae115b6288c406849b107a25fc538805902b10c5e56d897f101a288c47985ff0f15054e5698ae115ae171c1478adb12fe26bc5588a7111aa054c56c844d062e211c4cb431795b62034511815e82a7235456d897f101a29c44828c05135e288c56a8317108a212c5c58909121e070c67d85a902a62df218bc8d515b625fc4068a71135e288c0af428f81d237e4630863f1a66200c1668ad715c22b6c5718551135e0eec2b985c7156224ec23e85ed0c8a32c44128ad315aa194c57f8c771e2e3b74147854104ae14b474683171a8e20b46a7875509a220f4422884b1c2212146388ad919f2097438c87e71132350c6de870d053233a43e78d351de2380c32b8a2d1462147c67387f71c3214f46238e631ab2184c57b87e50c16268448c8bd709e513465708adb15c615444d783bb0ae6171c5588a230b762b6218bcadb0aa226bc1dd85731562288c4ed8adb0aa226bc1dd8573156224ec23e85ed15aa194c3f186391a422b6431c8a8d0eda194c1dd8adb1446350c3b4897119ce0b44268867d062d276e2dd8ad88ed3212c3b6865315620a3c38c8d430e1a1f3c6738a2d14622bc42688a670b521da46e845ed98162e7c56c41c1838217b20accadb101a23540ac499793ce32cc306491995d234d43fb472d91aa276a306c2990e59013e56d897f136226cc10e8c6d009d171e56d8ae114462b5c56989af123232bc2e38ad7123205bc5718541075a02143068913045e088a2e3c80d12fe23545388d0100b22414465845102be070c1068c6d046e06b42e381f7132e0b0c48949839212243c276491988ce2b5a404cc5b0441191663b86448d1334cc234431795b6202448c873a8403095c6a38d33062e1a24100898291c31dcc470431d877e31aa181cadd06060c7418649d7866a15ec27f49c595ba373411a44f9948a13e24d2cd1915b926365fc8bc8930734cc6ac869917b20754527496b88aa31aa470ce630dc22d7c41989a11cd63a345de48a58dc23bc43bcce8d0dde1eb441882eb109a1de2449c4f703be2d6a401c2cd0d651ff603382348fd323541a682d88fab01440d044f99c06268470c8bd71ab22c8427c47a18e3e1c641ff45c38b76212c2e1477990d60b54731896a89e730ac27947719c0a1e244dc86f914320a720cfc085033e1bfa3b7c62f09d91be63f286d390662d7437089a08da3113c20f41059c06384470c81048d9f34cc14e8d5917b22efc367462586d61ff45ec8bbb04e2315a12ecc6104ba2b4a1dbccf915b2318456b8ce91bde0eda18ccc6115a62b5463b831889f320c45aa82eb09f10ad615f8720820b34cc6308ad31ab20ad45df8b6b0c4a04144c6424b857e077c00f8021158a2c9c12546cf9a5a293a366cc61114a2b4a32fcc8d1916041436787948caf2d4c4dc86ef159918de27e8b531c9a2f645dd8c928c532ca44e8821c8c1f052c57343e39a2208da1dbcce90c510ed614c8d8c83d330dc0f4426b97b22efc696425d95aa31dc57f8b6a8487267c19141e9958a1fda091c6e116aa097207fc3b51cad03a607489af15c103a65698add01d203fc0918ae103d2127424241e981fe04fc09e80e915b22b745698ac915c229c40748ab114fa2b6407f8ad315ae2b742ee813d0e3228cc1218add15b203a45708ad301fe1f6c3f48a71156229f456b87191506) (ReplayFast.packedGroup 6 0xc746b88c610c7e34cc1668ae111aa207c3718c3f10060d1c6a386411a76353c67c8def0a9a1eac72684fd15a629c46028f17178a2a0c54489af146635ec20585fd142637ec50e8a21113a226c70188390a62048c100864318f234cc6b88a4f07520b5a18ece1118aa1c843da86250b6213ec3868d1d024625b420b840d1a360bb431083590435048e37088311d1a393472b8a3517ae0db409141af87fe05ac0148455063e10bc24d831d05e20c5c68d415395ae015c57088d5103e33a402781df0b363c5c6b88c610c7e34cc16686e3187e095c6a38c7715a62b5457f89ab1a76353c62b825d192e38143c48803068e1eac4dc8cf915b2222c37786e11de23b740d78dfb0c861f94418815316ea38446ba8e59146a0d047318e6b0c5a22042ea8ca282a735c402b8c610c7e34cc1668ae111aa207c3718c3f04ae351c56a89ab1a76353c62b825d192e38143c48803068e1eac4dc888b15b2013c0ef859b035e37ec32187e51dba33a478b8cf91de23a3473181531cb20c642ea88a4835f26bc53888d5009e2b4c4bf8be713aa36c44068b2910e221140d78515120e249c41d405780ae2b821eaccdf11fd042e4b6899510a636b44b04065932a197202bcad711aa2f4444589af178a1d9c25888d514ee2b8c366804f135e33c4445876703da100c6b88ad9080a0afc5e38c8f005210c42b4857100ae115418f842f12d60c741ea81471a362c640328395071e2dc44b240578dc23934630863f11aa1b344d5830f11161d9c4d784311bf633e436e8c3f0eaa13f4731882f1e2e013c18f86ef14ee2b8c67881ed17a23a346a38edd02163b747268c610c7e2354366830f11161d9c4d784311bf61b7461f875509fa2b4c53b8c051e2e013c18f8ae319e207b45e886e11de233a46f784730b22384462a8c71091a1de468e873700ae0b5a085c4d105d631e42c88e1118aa31c4246836b09f2042c24844d191aa1b3436e8c3f18c22e6423944b195ba16442588bc70de22b62258c76715ba127410e859115062a244d78ad315aa17c42f08ad916de312461287df163a24542c24491919e1342246cf051e0e1584258824700ca2bac2468491161911ce7268c610c7e2354366830f11161d9c4d784311bf61d5427e8f17178a2a0c5448a7715c633c40f68ad30c3e1b84778804f0b761bc45108e1118aa31c431e845511aa3c1478385610962270c04c8247148623fc5f089f315d624b403684728c7b1de468e87371416272c4e3897919f5101676e8ce90809048e6db8122880b100c74686e1009e1bbc6b88c610c7e23543668c7715a62b5457f89ab061e26bc4458ad9080a37ec15d8c3f0eaa2f440f68767178a2a2454186d31c2231c45a9851f1a3a1eb441882eb0e063c5c6a38ef11cc626840a98bd71cb2326c6ba886710d60b54078863d19f23c3c2ea82fc8e07235444581ed0b351b4e56a89af15a6267c24e85910de231242f8857b02e228745108a9511f228f2201cad30e462b5c56c88d50d9a1b4c56a8ad312da29dc30f8ae317a2222c4d78bc503be100c3b38bc719e22e7c64785bb081a28943788703009e2b8c18f82bf09ee1c82381ca911202201448487028e471c8c56e4735909e33ca391c99511aa2f44201849d0e0736b46f446f199e60ce2369cad312da195438d8403935e100a367cac51a3d19664ef86588d9b2a343ad810486670bc419946a9894e2b8234cc8ef11ce2bf22e4ca3312b60ce440c88eb0f523094451887b063e172233ec2e91105199e4718d5684d735c467c8e19117a35641358d228cbf26842148b5d16aa3c1478385d51cd6277c69187a488d30c8462e42619a8e353c39b8c5708d2368450582608caf1754354464983be166a234cd3315a62b5457f8c7718c211a225ecadd1c1e12f2270ca9513261e32163c2c7043910a65eb836d1dba13821d3caaf094d0c5e4d78428809f077c0274105874e2962027cae1009e041418b8ab1135e2b6c511828f15b22f9c4228485078629c2283ca67135e2ac438c870d146228b4511828f17ce21142428ad50ca61f9c58d8a6d113224cc48889910a0e1cd446f86670e0608dc3748da689132f5c1b68edd0911191e56a852c8c5b18b441789a11cd60d043cd834909110c5e18b8ae0855b0ab456d44899dca2ad4698886b1de22162024cadd1e0a2bdc6778489188e012231bce630f5a1b4a085ce6302150c5e56b8bc7020a2ac4569804f020a2b6456a8a7115b6203446a89af16521a9442283168bff1dd447045c391aa29c416d4105820a2b5a1d3cba314bd0cce1dc833282a739ac0a9815905d62f5c64d8867115e331a0d3ca710de104160828171053215ec144410595b62b840828847155e2f9c56c4105834e03a42cd8104853b288c4d78be7108a170a082c5ff020a2b6c570880d14e22354569897f144626bc22889d5062e212c4228c8f0ffe145448383a707e504166b88df918c218fc0d38d331006123c1668645196230fc3aa8c7715c2013c53889af15b6288c4068c5b15a6235466786e112fe3c5c74682991dba275418b8a6f0b16212c708864718e2351c31b82571a9e315c12e8e03020a0a7464b883115d20bac72c8a3517ae398c7358c730afe048a2ffc5ff0afe244c15f8adb034e2b4c2cd8ae115b2013c4d782990bfe15fc1448caf0816384478b8d7115aa194412b8df918c2))))) (q (q (q (ReplayFast.packedGroup 6 0x906070824083df2b7453888d5135e33c40278bf304121b3a018cad703de015c0188ad90e32013c1008ae1135e1c14571826104d62b7422a8c55049634d41b882350b6220dc62c426b91aa3542130c05700622b6438c804f04022b844d7870508162ff4519885110ae2e7424283c30b72013c217889301d107be56b804f15a6015c1008ae100622b641308add0dde318431f8d33059a2b544d584b5100634ec2178719135e1c140f7882d068e1694708826b1bf631c45a98d471a9e095c12e8dbd1a3a194c3f388991e2e3bc476e82e5009e2b4c02b820115c200c456c826115ba09ac2178719135e1c140ef8299072a322468d84df05d229c41f283e710110b9667786e10ef2239c4cc888b168237a2135cad50e3226bc2a18507165212141e1426195aa1f9c3298719135e2ff44ce8b830bca267c4288857143a0c4c2428a6d078507be56a89af151a1db46aa89d90c7230c421182d10b6a1fa2018c20101d22b5c0278ae306661b54018859504d500c61ac83a903da013c194842f04022b8c569857b02e2248416082b30062191c4eb82e5083a09841e982f307a236e2018cd35053215ec0f784d9065210bc27b8aa5017201fc2a2831d15d600c21d4c04f15c21a64445426b915a09aa018c03116910d6602784d9065232245698ae30daa15ec19d8647079509ae2ca8cd284032b8459c8056824725e4231405795ae048c02b857f1b49048e09180e91ae2318431f8c7715a62b5457f89ab0dae33a433c8cb1187e048c70780570afe2b5c5e18ad90a3e1ed43598347194e12f456e8a331a8e29dc2718ba5154e2a7c5708edd093a0b141008dfb1c0609ac3f2835900ae2b5456b8ad302462b645d28add15c2127427182c51466179453b899f13da28240b885f70f0217a41618c4c86b33c5c15d83591cb22abc74686e110620bac2bf8a3517ae31cc7318e6a86b333a456b8e0f15ba077c67c8ad50bca267c5698aff18ee35c4630840505fa2ba47128e27179a230446185e90afa1f7c39f81bd0ce2118c34842bb95ba28cc2f2899f0bee205c4f58a8a84032b84569880d144608042b185f08247048c57041538032092a091cad700ae15fc6d28ad715b21b846b8812318c218fc5698ad513560aec61f830f02a6193c0278057155e3a345d28d470afe0ea472683591dba0ffa1accd3303be095c14c859b0c8a09741448f171a9e1ca464b8caf0f5606bc70284fd1062398c4d08bd706da31cc7358e570c860d6450c44059396016416b4403863e10ac36843ff80ae2abc74686e1075239346b88c610c7e048c5698ad515fe26ac18782bb187e20546fd875509fa15fc674851f107220c41758cf91c06351c77881df04ae166c78b8e631342197c5eb8d1d164234f21d4c153009e015c557831f0afe10bc172895f0772210414c828a86b314f46fd4261863e1364234831d08f200c446c836706bd054e56b80570afe36940a941af948a20e4708840b1bf5054e56b804f00ae2abc1ff812303be166c78b8d7118c218fc63b8ad315aa2bfc4d582bb187e33a433c8ad918fa09846a68e050f120c3c3d589b919f2095c6998edd14e223543708e8d154e2a7c6a386ef0afe3bc4731882f05d606bc1ac83a90c6e37ec6ac897f101a20f415e86db02a60b5a1ffcedd1ae2048c630863f18ee2b4c56a8aff13560aec61f830f19d219e456c8c7d04c21eac53888d50dc2015c5578e8d1a8e15fc77882011bf6380c3c489b907fe35c40918c610c7e31dc5698ad515fe26ac15d8c3f19d219e456c8c7d04c208046fd8e030f120c3c3d589b91dba1b8402b8aaf1d1a351c02786ef0afe3bc45718e63105e0bac67c8403063e0b940b884d908d20c7423c803111b2275c1b38b4888073c5c1d48d1d0f5a1be432b85ec87ff3934602883910620bac3248f1719f20ffc68e8e57146a33045eb85d518e60bf46ca43ff98c22b4c56a8aff18ee19e46b889ab18fa098431f82bb187e20e47018789061e1eac4dc86e100ae2abc7468aa7153e351c2bf8ef1133e17941ac8cc11cae190c17e8a0b139635f21d4c04f00ae2abc6b8812318c218fc63b8ad315aa2bfc4d582bb187e33a433c8ad918fa09847018789061e1eac4dc88d51d1a2a9c54f8d470dde15fc778899f0bca0d6431b864305fa34346878a0b13961d34384854b098235f4541846312f222e4270435995aa17944cf8f051e0e28dc32c8ad50bca267c7828f07116601bc51b8cef13be16ac3ef8671182625e445f84e0863b2fa4234420191aa2b4c4da897f0bf62eba0d7cd710246318431f8c7715a62b5457f89ab057630fc70287891dba0c3c3d58d47009e1bbc02b857f1de2384450c87710f5a17b42ea878482a7205c45888a282472b8456b80570afe36946b88c610c7e2f0c69982cd19d2190425a8c3f03b6013c0918a71151a23544d681ed15ae166c78b8ad91d1a1b8437780570afe2b4c56a8c770d822bfc70885a50d121ed45a98cf902a639346028a451062398c4d0842916aa39ac72b8d1d1596203466782d710d1054e0f6857f009e0c7c2774123955e015e02b80e9009e0c7c02b8ae114e2318431f8d3310060b3446a8d7115c62b4c40f89af03be351c3718cf1187e0d1c0a98455186e0afc3ab837102462f1c56b41239e2e2b6456b8ce91b4a0ffc01487a10c8205ac69d8d4f0a9a1eac0d78e4d09fa) (q (ReplayFast.packedGroup 6 0x150404584271126316422784db1b5e30e46b68223032a0214015824a833f239c4cc8ab10ca625b46f48a7119f6217442d81ab090a0dec59d40e995c2318431f8ad300522b5457f8c7713561b5c0398b1f0d66351c699894504ae0c441a3803103ca2b64778804f1ae2315c3d5819f0bca267c1358e8d05fe393437088d514e2301456b840519f203a45b586ef192e0f2c1b58c811dba0bac67482bd1a6e28d45eb8c9b10ce099c18c8dfb0e5a185429e42ff8062013c2c0831f01d109ae5578d7b15ae1c7c14c8ac2833f384403982571a8e3184569802915aa2bfc63b89ab1a6625146b88c5716d6325c69c804f15ba1bbc31f86d7163e0c443da8b070d660d1c3d58031063e067c2c086e10666393469b8a351d1a2f5c1b68ae114e223546028cf915b23bc476e8c9b10ce099c6ba880d199e0b5c674826a84cf013c018831f0b021b847268e8d1de21fd45aa8213069e398c3f9419f9dba013c56e86ef00e6095c6a38c6115a600a456a8aff18ee26ac69989451ae2315c31f86d7163e0c4470887b516d6325c69c8b0715b22b8418b8d7505fe1b8451a86b3068e1eac1998a71133225b44738ef10682099c571804f006207942a083c1033e2b5a133ce4d15ae198c3fa88811936219c0188ad300522b5432a81e515c22b64778891305861e9c57b83d307fe3c2c51383491cc61fca0cfc26712260a640cf421387a20f541858315076e3b7440740738062084c1dd804f085e00a456a8ae315a615dc1ef831f07c6145c2938ae10b02303421386390caa14b424388e7089e114c165830515b22b5c2df8ba905420a6402a86bd01160e1c62c889309ca36bc5848d6d033201ca1f1c03115c6084c1dd85770a8229321efcad300522b743608ad883f707c40fd87a3039a0f7a109c21315c1081649382050df90d3664d8e6b07a62d541858a27062a3c2c1db423d8f3208dc37b879684272b641a68ad300522b545bd803101e629c44d783e3009e0c7c2bb83e711aa301431c81eb0fda2b5c489846702d61c7c0b783f50836261416886630b26176411b82130be20004402821b11fa023c11e877e869b2b6456b8ad314e200c446a8c0507c615dc0148ad50fda013c18f8899028a08dc31c8d21135e0f9c54680f300120d34233816b0e3e05bc1fa82130d020b4422b891d0d5a177c49486b9043a2c7440281c287ff0c2c1db831487cf2abc32a896d16961c6a1f1cad300522b743608ad8875f398c1d74145828605146238d0907c50af618384251c0a0af2184c4f505820c221eacf1119fd0f4e7878cfe87a33b9c77c43cb9c0a1e221dbcf171a890ed678b886a86173c5c18543af8fc220ca1d6cb53105d0ea63f0882e86b32d4c41843338fc220c218ec6831cb10bfe6ac8e5885cb30bc569426b8fd62fc2130c47d16f109760ef860c849707941d64241962a0f52091c575024500264d18008842704942c441fd868e329a0edcc3f03b6329a014c031005207f457183bb108507f60278031005209045288ae115ba09040148031009e26bc56c81fd135e07e46bb824a83fb084c19681fd1602092e6478ad6848315dc018420194ce2a0c53241ef915a3082045c269011604c4113410b95021d22014cad70062042c570802901e61f5a085c57700610196429810b00ca2392091c47508d103ce46a89af14e22ac45a7409b924a263c4bc83ae80af05c42674029806215dc018802903f2323c56b4029806207e456b8ae1178e00a456e849d01d22a0456c871915a61f440188ae30aa2015c46a8ab1170626bc6688bfd1442287415f88570eba087459989350f96243c3ed812301e5015e01480e90ec100a656b8031009e015c0148ab7063e07e44cb402995c21154027831f15c62b6401880570e32154421a81e5178e00a415f8997166e35ec33a872102d6315436783f509ca142c2158c3916322edc24a809b05fe0ed202bc5770063015c558803083b3343468781d90b9d01265338a8314c500c656c8ae1006229c402b88d515a630140f780490e322b545648a331885012656b8ad304022b8401881ef15aa23545e2805711161dcc3ba804911aa25fc0d3890b0c5101265388e6316763a345f28d471a6631844d58d3b1a9e095c3708e4d00922d547358e571a3a09746de404995a6015c1008ae1006229c446a81ef11161dcc3ba8e630dc239345f28c610c7e34cc16686e315aa26ac69d882d10060d1c2d284fd105e013c56e86ef1c222cec7468dfb048200c40f788d504022b8402b8719009e26bc3828ad311162b547268add0dde38445388be518c218fc69982cd0dc626ac69d882d1bf631c41b58803068e169427e8d471a9e194c3f3889904ae3bc457184d909d615ec12e8ac11dba36f40248d1d1cae17fa120cc711e2e0dac4d0848883df2b5c46a8ae11116015c4d787750ee61c640f78bc70cf507be571803111aa0804570888b03da29c402b8be5135e33c461b87750ee61c64027870504ae351c7268d3318c22b7462a8455178e369c0f78e571a3a26ac69d8d4f1b7a1edc0a982bf0d9e0dc427d8389076e292c63c814b048107be571805704022b840188a7111aa2f9438c804f135e1c1444581ed0ee61dd462a81ef1d1a39347088add0dde318431f8d33059a1b8c4018bc71b4e37ec412882b09fa3c5c77881530ac226ac69d882d18e20dac7318edd1025) (ReplayFast.packedGroup 6 0x267c2f28a33077e20d42fc838308ba07c42be408591aa297431182bb0a9629ac1d182e11386164c256862f122a021202ccf0700b2393437085731cc6015a1e9c8f715a90ade570834315b2304438f840b15b610dc51985e50b9a1cfc01b87630f460adc174851c81e30ed451c83151a6e03c473589b707a9015e34e805680b32b6401b8add133e179451983bf106a17e41c1805911550f4656e899f15b2179451987650ece33942c88bd50d2e30944558a57039e0604153862f1142308c326437d89c62cea1bbcad914660df41bb894d1a950f2e4cc83ca852f0a5c68343cb8caa37a2173c0f105ce0f521dbca3904550ebe6e48ada847b2a343ad863904790ea646a8a7715ba23d41fd8747139a17742f185050c2e087466a845a807700ec1f98d5a86332b542f28319129e26a2121cad915aa1f9c121437b910a158c10e43798586377a1aec95d12210d3e56a8add15b228cc47c8cc4815729d45b040a795c60504051871f142613ec25280a701560682170c6bf05c108ae58383af057a08aa1a6cae3145e11ac0a08bea86931a7c199c2e913c90b7653b84930ac218744958c17006a0e546cd8dd8849f2b5c14f80a31bc62d8a041c3c115aa00e414f844502d605bc42080830871075e56a8039053e11142eb81d70107020c16e85650199075e14f8039071a175a003c29f09562784159824f03ae001a198c14b0c610c9e53a86e486470c9c5b040d181a220a218ccad51336245a185c40b15b908f60a48143027a1fb411e42ff85862a6215cc2b918ee2b546a488d716d50bf614c81710525099e70787b504cd0b9e76e8a2680171bd400542c795721532138cbd9177609c215ec9a10dc109ce1398adc84d7268411542679c1e2b741d483ad160a28e202bc2eb00ad08be60c824884570bac5eb80e8842714ac56c41bd95aa1ad43b7412194822cf2074cc9b151e03a207fce0f01fd03a61da83d31a2d015e4d0884d17ae0ed464d805681172a7c510873280af0f4c65c404f95022b82018c0370e7900a656b802900622b8c23a804f15a60de402b408591221e0a03fca33188500a60148ae080e73a345eb8e63069900de16187e7122500a656b8ad900fe28cc0148ad5133e17940458ae3006201cc2a88ad30de6138c53981f90aee00dc04d819f010a187c46a849d180a03a403f8085093a00c446a8ad30116187c0148ad515b2138c01b819f135e002451985e50dda1b9c090865110ae342c33d84ad153e295450e85cd037a1f7c17386710d1a160a074c23704260b0c23f85db0be6262c04e87650dd61e0c661890d07d619cc2c1408580522b5456c807f15a6022c2718037033e17944cf8ad70de600c40fc8577013628cc07488ab065a2b6403f802915aa2b4c04584e3006e26bc018804f0aee1794042858084272b5437981f91225067e38a8331058903a656c802915aa00c4569808b0de615dc56b81f90586244a04dc14300b102165198aaf10a619b419c403780622b640148ad515a6022c379857703f229cc00484e315ae01fc519899f15c61544042861f11aa12744698c05058a00dc07486510be21b9c61a89130dd60d7428482370586052c0ab874f0e96026c57383eb0fb219cc27940e995b200a456a8ad30116138c03f8085093a0b14539803111aa30140fc899f0bca2b8c2a8819f15b200a456a8ad30116138c03f8085093a0b1446a861f009e0c7c4d78a7300122b5c51985e50dce048442b87fb0cf612b454f8a1d144a17340748240833f35f45bb85a9058613b42fa835d0b220b1a074c7df0ce102164d7802915aa2b4c04584e315ae01fc56c804f085e021455788530b9219f419c407f9dba01fc746804f15ba1bbc630863f15a600a456a8aff18ee26ac36b8073163e2b6404586f31ae230fc7088085102a37ec63886e1061e1694726836b06b20bac01b8a730062235460282d70aee351c7788ce90a3e28e469b8a3517ae326c43380e916aa084c1a78cf905fa35d473187f2806f2b4c0148ad515b2022c042803111aa2b5c30f881514e6138c027831f15c615444958663182e067c60782e9100a17c468d8037058a1484245835d06c625320cfc03111aa013c18f802915aa2b4c31786b5125613b460782d10a4503a67318e6a810b00c42bb804f063e160203fc9af011629cc0148ad515a6138c56c865513322abc473808515a600a456a852d15b2022c3798add00622b8c027807f15ad021630f896d167632b43318765010a29f435b890f0b4102164738aaf14e637a442e885b0dce0fcc11b880b189501fe1e0857703f20c7c2a082991586210437f807f010a244c117822b032a04c40c98c5e811700c42bb802915aa2b640048ae1135e00c40278ad301d21f9c329871915621c1404585e5133e28cc6bb839b170616043bd86bb143a29e419188d51809022e0458e8d009e2b7437780731a8e3184569802915aa2bfc63b89ab1a66251431f86d7163e095c18886b3068e16947088ae1135e2b64074871915621c143f38653113200c477885811cc6393437088d514e21a740a28c0515ee0b5c11b81ab19f22dac6de81af13422f5c1b6884d19d2182c69c8d371cd62d546bc8213069e1fcc6ba872d0c2a369a045cadd15c226bc56c804f01d21c64558870515a600a456a87e70ca622640188ae3062e2b5c0cf8299061210d40f283bb085e))) (q (q (ReplayFast.packedGroup 6 0x3a3406d8c77104e1b7461f807914ee393456c8ad7053e0a2c38f834300b200c45708edd146e1bb44d782b71c2220ac0fa8a13095a340c4ba40f1955e0f2a05acd1b06ae2b841748a250dda2f7a03ccad7053e0a2c0b5865b04220efc03c405980b22ce457040598062235473180591ae2060401888d500b203c44238d711cc62b5c1a18c110cb605ac6d580b483032b5422a810b108a212c6738c3514ee32ac05a410b80622b6c06d885d155e216c61a84a715c102d653b88f50b16212c77886e1178639344238e8d107a38445ca884519f22b645708edd135e33644068db118c60dec4d38ce90c7e26ac6f7861711b61b741878a0b10de30fc41587371bf202d2078cdfb15b6012c6b8803115ae016421b80390166036c63b88270cb630440b58dab17861b7461f8755053e188c3708a771c9a2b6438f8343065a107c1688e8d0dde23547318ae11dba03c472686e11cc637ec56d804b00622b5c02c84370166036c63b882717861b7461f87551d1a3b74570832d083e0b4437788d515b207b43b28767006e16440858e1118e20dac778805681e326b477880f10586377a078c10b00ae0dac6388e110ba60da40f88d1b05d20e8a05ac83901e102ce42e8aaf10b630d42538ae080b3016459c8ae080b32b8456b8ad919f202cc1088bc30d3606046fc8d71091e0d0c05a8e8d14ee235447a858b0dc2393402c8cd91c22318c6748ef1105626ac6f786dd187e398c638836b1dba03c634e89a117ae0db402b8c9b0baa34c439b80f0816b02cc05a8ae08423084457042738ec21c6455780090fce1f3433482e310ee313a108c03115ae2ce405a8c110cb605ac6d541818166060453b88d515ae0a7c21b80390c462c541f98ae1030229dc01888d515ae0a7c21b80390c462c5456c8b3919fa288c4398cd9068630444be887510fe036c52b871f15aa1b2425685d90c021d2c5b6418195ae0a7c0c083b9077a21041458b3915c106060188437128e2b8405acad715b22ce41a18316816702cc0c088ef01ba2b82059cae11bf62b6c0258d7115ae30440b5865b016a0efc5e180310166036c63b88270dba30fc3aa8437063e107c1688ad51d1a1b8414f80390c4629dc7268e6311de2b6438f8343015e1bbc1088a9f021609cc76e81f484e72b6400484ad144a28741208cdd07e508464d78ad50012284c5e28a11145a289451082410ce20fcc48786c51a2506063b0803115b610dc0c08ae083eb28cc7088ef118e20842085c9af15aa2b5c14f8adb086e00e43118031063e2b647828f0705ba277c13b8a75046e1e9c2ec86770ca211fc2c1810b121e365a059cad7053e2b6c21b8039182205ac32d80b5077e188c53b8ad90e3e0d0c0578031155e02cc57a81ed0d5102ce4778adb063e00e421b80b315c102d656c8ad718221c7c1a180af00622b6c18f8039086e0a7c0b6894711aa01e453b862315c202ce55789af15e628445128b4d04820ba4633894f11f901e656c803115b605b456a8437063e002446a8947155e2b5c608816b0e3e196c1a18039053e2b844d78181009228446c581ed144a2d3451083cf05e22a542eb8079175102be0188adb15b202bc3f38ad502da23bc06e8ae0815f0b0c0188adb063e2b5c01c8437053e2b641a18c110cb6244c38f81ed03ea2b844d78a73030223bc1dc80b5016602bc4d6889f161e2d341ad855515062abc54f8623095a2b8c06d841f09f628cc5168ad506ce02543f789c5124a368c53a4181874e251a018cad700620aec1e283c710822b641c1871915ba28cc14f81f901fa06041498ad5065a20f42d6885310a2215c16185e51a96267c56d875f04e6052c01c826d06fe06cc0d68623158e013c16f885710a21d7c41e8adb15aa0cb450484d9165629d437242df85be1f243d886a707d62b9a16fc7190bfa2cac512832685772b7456c83830e3200c45198ad7053e0aec6218ad51b6630cc0b5816f05be2b1c56d805915c10aee56e85f9070600c456b829f0576060216fcab70c122b820c0cad90e322b7451981f91b660a4c56a82c30bca352c4cf8c25111218cc66282a7103206043e087af182a06b4027878685770e0c56b816f02d605c416f82bb15ba17e456c8031158e2b6c56e8a33160226ec1d442bb95ba17e41c1803115ae0a7c2198bef07a236cc56c871915ba28cc56a82bb1a96309406a86650f8a19840d9846c87a300c456c838315ae05c40b5816f0e322b745198ac715b62b842f789ae85bf2b742fc8ad907061c640188a3315ae0a7c16f8db315ba17e456c83830e322b745198ab715ae05c45098ae0878714a41f7438395ba00c456b81f91606196c1fa85f915b21f5c56a8037119a0d0c5198a5313f62b7456c8ad50bca267c455862f0ba2246a018c03117850aee56c8ad50fce3312108c36b00ad07c61f9890f02ad021656e8ad90bca28cc42983191889016666d80590e3e304202cc9af1466336c1a185ee80632b5c56e8ae1167226bc53980310dda0adc47b8ad480632b8459c83d31de2077c56e8ad90bca2b5c5198ae116720d0c608871f135e102c56d8ce9009637ec0b5865b1ae23b74707829f19f2323c018803718ee209c06986dd187e329c63883d1074e3a3402c8ae1135e29cc56b829f15ba2b642058adb006e0f441e18a9f074e00244cf85e5007210dc59c8a330422021456c803715ba) (ReplayFast.packedGroup 6 0x16634e826a809f0c542bf82d48097271c69689630c0d00c669c8121171a34da015c031005615dc2bd857f15b22b845f384a71096211461a4031805615dc46a8bc31bf600ac2bb8adb00962b6402787191ae233e438f8ad7053e2b844d7857f113e07b414882bf18ee209c36e8c3f0eaa33a40698ad50e3a30d43338bc51dba2e0401886ef1de215ec7318009150612747088c7100c2085410b8a1d00de271c4ad8737016628e4746822a809f01a463c88270dba00c402280f515aa00ac2bf857717a22b6c377831f15ae00e414f8a77009610dc6fd8ef115c615c42b4857b15b22b8476e89af113e03742b08667009e37940f68d711c2230fc4158e6318e21b8402c83ad1c9a0dac4d0834101d22f5c7468bf30b76289403c406995b200ac2bf85770af62f4457089af009e384444f81ed15c629dc6f28bc515b600c418f8ad700720a7c21b85710ad2020c708802b0aee2b844d7857f113e07b45718a771bca2f1456d8031063e2b5c01c829f086e15c42b48ad909f628b40308455057e3154034814101262c64070825904be0e12034c5b1013203ec5f080690199020e5ce8a1706ae28740418061048e026415f8aeb04c62f8203cc08306ad0186015857715c226bc2bf804915b200243708e6315b600c4377804b105603746b8889f03da2b8c53b8de5178a3b746748bd1063e2b5c01c829f086e37ec2b885690af633e463b882701a61b7461f8c71075a01e45128a2106ae020c53a8a9506fa3a34175806080f32b6c01886ef005615dc025882b1cc61b846fd8ae101ba35c463b88270dba30fc63883ad135e15fc0248ad90012227c0f68bc51dba0c7c56b8039053e10dc77885710ad215ec2dd80b31d1a0bac03c8a7501162a540308d1b05d21df45fb408386e205040518279045d018653a82770dc21bbc7788ae307220e5c03082d7138e264424140618e6e28e458389a117ae03a462989f3019a0acc12d806117c101e676e8adb0dde00ac2bb804b10562b8406e8d710dba30fc21b89af0af615fc56c85bb01663a3444f831f00f20ba43be8bf680f337ec6388e6315b61bbc5878d1b0ac20e3c0ea8737076d013e333867a80632b6456e8ad7053e00ac2bb857b0afe013c01585770af615fc56c803115c1013e56a804f15c10166015857715c226bc5398adb086e0a7c01c8089063e28042b885690af615fc56c88d51672129c0278bab193a07b433f855502821ddc15f8b190522096412f884115d63752027cb39135e129c0f687650ece2c8c6b1403195ba26bc25387650ece067c33d402b80b2020c1dd809115c220544068a2315c61544027807915ae0f1414f83c701fa2b54444884107922b6438c80311562029c29289af012e261c3dc856302662cbc11c802d00560dec1d88a751152206a01dc80d0e3226cc4d885af18da30541b985c1007502be56a85d9113202bc488409195c22b5c14f8adb086e016404183bb0072188c0188ae302460c7c0fc8551009e0f141e380fd15aa21041e4810b15b201e438c87611562024429286f3001226bc10083ab14ae29d405a8ad50cd2362c3e68c6707f2240205ac41f05a202d41b3836306e204ec5b340b59a360ba447f892707e607c44878c230bb225ec4ac8600810723540188083128e029e21b8adb15c2203451189af136a158c0ce408391a22b6403c805915ae020c2628dd30169020e5708ae301060164027807902162b640188ad7053e2b6c21b8039063e05b4091862315aa024456d831f084e029a048cae1135e1bcc53a807a810700c402c8dc315c6239c018805900f2370c55b843315b21c6457089af089a2e9c56a8083108e287c3b0820104e5020e01880591b8601e42198ad9156e2b840fc89af089a2e9c56a8669155a113c1688a730612042c38c8ad7053e2b6c01c82a10106048c1498d8b0302217442d875f12862c6c1c68ced0122093c3e988e9144a136c6eb8ddd043a0a545188a9b0dd60a14221820700f60b820c0cad700b22b6c01c843300622b6403c8dc3156e26bc2268ba715aa16ec512824f0de5042e56c805900622b5c03c87e715aa0cdc14f8db302d60e7c56d83f512ce30cc08581ff139d042e5708adb016a37c447989b50a0902d65708316815f1b2452b407b95b609fc1b88d1b06ae0ba451281c280f301ec46a805915ae0a7c1e1834300f200c456c8ae1144626bc40683170ac606744a3407995b22b5c018805900f20a7c0fc828d05860d0c3eb88d507862b6c21b8039063e32a43118427014e2b8203dcad915ae00c402c807903f229dc13f88d5053e0f0c4da8adb15c610dc01c831f016a0dc403d8a750bae26143fc847a814f26bc5578adb063e29dc56a80af135e2abc56d87650ece2cec5f980a6815f3344057895d1296319c48040af95b60f2c053ca750b7628941ab837106c6029a03cc3431b8601e418b8ae080f3370c14f828b0fae07e456d808315c5016602c8b3915c1016602c88f715a9016602c8b3915c1016602c89b500f20cb456b8ad900b208f414f828b02d6196c1a18d710062398c56d8dfb021610dc01c86ef009631dc05988271d1a36ac20f86dd1c9a30fc53b8755016a0da47088c7106d61b845708edd146e3bc402b407980b226d456c8059047a1b8453b8ad71ae200c4731827f053e2b6c6fd80af086e00e418f86ef009602d41b88a7501e2)) (q (ReplayFast.packedGroup 6 0x4cc03682210a1e0d3203ec1c1038628144fb8213037e06e4357407187e61bea016cae1005a15dc034802903d603dc56c807115aa1794094882302e628cc2e6407180d22b544cf8ad90bca031407b80d9005200ac0f5829b0aee0fcc044809d0c5e07cc11b8005101623543e18a710df631a402680c70ab609545738229120a01c403e8887046a1074089894f0625022646a806915aa2b642f2899f01ee164c06283f301b200a42bb8a71097e08dc61182a707fa2c5418c83ae805b2b84034802903d603141e383c5164a02241e4806915aa267c06c8029005607ac14d8005101614446718927013a1f0c07e87bf009a030c2ad8245045201c41fa802d15ad022641183c9077603dc2bb80890aee00a41e383c5164a07ac0348ad5018a2b645708823079228cc3df83f3119a310a044ca7115aa267c56c85e5025208dc13b88f1011104a656a8ad91466233462140fd98d229c2062c02903d615dc56c88cd15ae05240348ad515b2176409f813d01ee055c0ae873d07e22b8c09189fd02b6055c07b806915aa2b642ec815d15c6048c56d83350aee11d456084d709a600a43a1814b02521cf427d874502e203f406c829b0cd210b40a189810e5637c41fa8a9b005a0dd4062849f015a15220adc91102c6056c380415d805205c456c815d0ea205945708d6115b6059c0a4806915aa2b642ec80290e8a05842bb815701ee0c4c3348ae10d2605c40f5885f0ea2358456d829b0286288c5388845030637c20b3ca230e01055e014874502e205240348ad515b2176409680f715ba05b40ae875102ca05840ab8ae11ac20e6c56d81770d26059c41f89f1146614d40d981ad14e215aa0b6c06915aa03dc2e9416793d222aa0a4c02905a201a456a8577133e266456e8695066a107c21e814395b601a456a8ad90bb203dc5708a2311e620344fe898b0e7a057439d40fd83d615dc4908ad681ef00a40348ad50aee02ec56c40d995b201a456a80d9005215dc05d88990ca61d1456b40d995c2036456c405380560234219829b1692033402987fc81b3059c0148ad70e8a01a434980d914e203dc196833506522b745648adb12fe3604343814281ef15dc07b802914e2036456b869300d22b543a28653130a03f40a4823682cf0eec4218ae2829300a45388ad70d26249c37e88d48287249c47d40fd8c3603f40c888fa81fb2b5435a89e509da0b444a88c7e81b303dc56b8ae30aee00a40f5847514e21a4c0348ad50e8a194c0b880bb119a050c59480d901fa274a0a1cadb086e37246e78c0d069e255c04240fd93660fa207bcad7005207ac03487450aee0f141e483c701ee2b8c23a81490d262b5432988cd01b22b6c0f78c2d15ba13ec12140f787922b5c014869307e61bf453840d992fe2ca407b85af0c2a036207bca7113a502ee16187e7080101a60148ad902ce2b8403481eb0aee23340e681db15b605b456e8a330bf2284c07b8a4915b610dc14d816715c215dc034816d03e2359461e8ad71742289413f81b9037e2b8c3d18a7f03c603f4174816f02d62c2c43e80ba81ef15dc0b381eb119a01a40ed8adb02da2b742fc8ae11466284c0fa829b0e82262457081670aee01a40b68add03e22b5c5128d650292050c0e280f702de14cc03a8ba11aee2b1a0fac2c30f7610020f8cadd0bf228cc0f588cd0959076e6ed8ae0839b0734570816703d615dc4668069088e20345118a7111aa26bc18b87c708162f8a0e6c57700d22b6c0b381eb119a05b456e85f915c228cc5098ab10aee0a6c4c4416782ce2b5a0cec5770a7e10ec15141678aee05c453f4069878a0f1c034884115ad05163ca87f71256279448185b91a0902d656d8847016901a62bb8a7e806f2b84014806902de05ac1fa85f915ba00ac0f58ad5006e0a7c1968a71028a0fd401481eb15aa00dc14f832d086e0fdc606894b12ba28ac057823707e62aec28d414595b6212c4238b95101a10b420e8df10836279448288fd15ca10ec2298929124e0fcc2ec8275122219bc0b382f50b5e189c62d87391b8a2b7c61c8465168e0a0c4f14069828a2b8456a8029104607ac01b829f033a00a441181eb15aa00dc466884b108a01a43e087c919a101a603489f9090a33420cecadb015e1f043e48cd0828b0cb40148823028a2b541f9819d15aa0fcc28d81cd13022aec5708a70839b2b541f9851b15c6073c014829f065a076c56a83f30a3607340148c6914e22b820edc6a305ca2af45708adb111e10740f083f4833b08dc51582d112a6107c57087be830717643308c150b5e09b42b583f5035a00b457d875117e905160f58ad5006e194c44c8ae115aa130456e8145046e081453841818d0e07da09dca8d18dd03ee25a81da81eb060c07d80f515b5042e5468a6081f72b8c5388183101a288c4d786d9043d03d656b84d91119020e5128a231aca020a070cadb1bf61bbc00a882a809f35e443383b505ce013a06ec021003a3b742b080e8814f10f421980a6816b25a405340b38ace1122054c2770222314a053cae115b620340af40979562222a049ca5714ea1c3a048cad7055200cc3ea80c8811724f449f82d681132b5c1548adb0072136444680a3064603da041cadb15ae0d5c1b88131014602a41144079811a0abc2a3822480df291465a836a80d32b5456c85d902aa2442030cad90e320ddc1b484b906ad) (ReplayFast.packedGroup 6 0x233405d8ae1065602b40468087013639342498add1c2201cc04840b5816a003443e857700d22b54014800715b600943348ac703c22b5a05ac6a7193e2b6c18f8a7115aa00ec21b8a990d5a0fcc044827f010e0dc41ad82e9038626ba039ce630dc2001c56d86ef00d231dc2d38029005634cc16680310dc6095c6a38827128a0c446fd8c7106d62684070869d1de2020421b802d0aee2b840128ad50ca619a43308c631d1a16bc5eb836d109a3b740398d37147236f456b8b6b0bd629c403d40918d4e01540208ad680c32b8c2a8800715b6003401280690aee2b54014803b0b6a01d40408437005a07ac46680bb15c2247c04880c5119a2b6c19580b515aa10dc056808d011e160c34280c90d96083c2da829b01b219a43e48661083e2e5c2d7806103961d6450b8861146228b41b78a7916fe0bda06cc6a700aa010456b40c595ba12fc04d4091800e2b6c006802500d215dc56a8029007616d403a891f060a2b8c0408ae10536092c43e8a711ab60ba404881e115ad02d65be805500822b5a056c43705362b5458880890ca613b204dcad514661794238859301921b0c30c4091916e0d92040c00700522b6c01c8ad6801b15dc0348ad50052001c56d803b086e02ec012800d002602041e381f3116e0fdc04e86690d5a022401c8ad681130a6c0d180c280eb00a42bb83c911a20fa4654826d161500c60128ae101e5001e57089af15c2288c228857700d22b5463b8029005607ac016802515c22b5c67488d51de201d446687c9144628443308c6d000e2ec467c80311256203414d8133044231a4538403181a6095c76e865318c61314466840b15ba370c7268e111a66169c1668115096a3a343708e630d66124c3098ab906220d1c2d2869d05d6213404486e90b7a094408c8307148a268403980308113288c22840079dba00b45708a23005207ac2bb88cd004a01d43e4806915aa102c56e844d0ca6318c2628ef115c623546748ad7101a16e429f853b18b6070c670839d005200ac699806918ee0aac56e8577085a370c7268e110b4e0b3408a84b51d1a2b843708e63004a00b435981eb0536095c1848adf062233e40ec83470b4a0c1c34e8a4505d626845eb8c9b1a62001c03980318062182c6a380f2800f3c14249812d000d01d62bb8029004a00b40348ad5098a00ac0f588cd15c2102c56e8dc311aa203451180bb053602242a1828f14e22e2c62d81db18ce01d46348df10a320882044c025156101f654c89370a1a08da038c3c911a2251a01dc43700e100960128ae0806f2b6456e8a3315aa267c34b8cc4804b2b5c014829b03d615dc1f7806900762b6420082c315aa01f4012857700d200a40f58401058600ec56b829b07de01f40448823144a288c6b2819d15b610dc18f8947169a109c1ab88d1021200dc04780811262210201bc029005609a421b81eb053603345d680ad1a29009601288990caa251c21b8036804b26bc0168029005607ac2bb8ad9012223440348401058600ec56b829b07de01f4044802510460c5c56d8437063e00e45388cfb00f6070c64282e9032a2722048c0290aee100456b829b03d60fbc03482c3007601f44a38437006d01f656a8add133e01f2044c98112da116c4a3807d95b2233456a8add146617942fc809b115501d646a81a6807700a40f5857700760f141e385d715ad01c64cf8b3f01f100ee570803b006f2b5c56d880d14e200a401588d50aee00b456c831703d623344d7840b15ba37c457280251a02251c37d8a2308020b0c14d806915aa316c0ed815f0e720884196820d0a2e144c11b803705a2176413a890f0b2500ee012802d005200ac0f5857715b2233420082c310460a6c0348ad5086e00ec03a8427083a0b440848ad704ca00e452b843500e22b8404380ad01ae01f429c8131032a235418b8a710af2021203ec087007214ec10c8aef09b6068404881d3020e08d4176835e80eb00a421b8823064a01c456b403b805210dc411803b064a01c456b403b80762b5a038c039112e210201dc0290aee100421b842702120b4420e8ae1004a00b40f58ad9119a0b0c411829b00d2099401c8897108210d4047843715aa23545578b5914e226bc042826906b60d5c2c38a2512962842012c0290056208c016829b180e10cc046893900ea0094014857703d62b640348ad5007601c456d8ae311a62b741e081d715ad009606180250326061c0c48137026901c601d806915aa14b201dc02908660eec0f5857715b2233420082c300d22b546138dc308420cb456e82d109ce28cc2f2862f115500b6571802d15ba00ec56d812315ad00ee0168add0076153c038403b95c200b456e8ae308ea15dc5118335018a0364014802b03d60a6c0348ad50a6e0f141e38a71164a208c01d8abe80e300b456e8335005201a456a857700e20474216811b078a0f1c59284c5104501c6570802d15ba2b8c23a857714460cd406280d9005200ac0f5829b00d22b5403883c5078e2c944118abf14e200ea038c071005215dc0f5829702e22b5a038c57715c200a45718a71005a2b7451180c5108601c40b88ad680e3235423a8ae1066a2afc2d181db135e02d4038841c80772b6426283c907762b84406833500fa0fcc63486fb1ab60134063841f05ca0d4416880890076280c30886350d6208dc0e7891e81131ce42b58dc513c2)))) (q (q (q (ReplayFast.packedGroup 6 0x2b6456b89cb141636746d08d0f1a1a2b6c01c803b008226bc538802b15b22b5c4f7800d004233ac696880b18b5003667c802b1a661bd4003802d103e1b8c56c87191ae230fc6fd82571a8e2b5c3d08c77104e251462b873115b600543aa89cb1b3a2b5408c8edd1a1e1c943938039008201844a58e8d1416155c3fb81d5001a001433b8b76801b318c46280251c9a325c006812106b228d41758bd71de2037201dc05315b22b5c56d803900c22604020832d03be29c401582991b3a36846868021010e306c6758d2d00d603343458199101600ec4e4820d07ca0902029c1d50a022d8426f8b9d16ca17f4397856d15ba2b8c029837106021b3c68d858f07e60ba415388fe80c301040168007135e29c40158ad915ae343c686806715ba28cc514885110ae2b6c46a888b0d4a018426f818f03322e746b58b2d19d61c9c392815102f205a456a85010d5606a436186b507fa160a030c02d00ce235456c8ad715ba28cc5148adb007201042d6832d0dbe0182033c8d50082001c4d78a7115b2272c505888b00ce2114406884b1b620fcc28a890680cf010419689af14e22b6456b8adb007210dc0308adb15ae343c6868021071e014c28083331a350186020832d135e077c538802b15b22b5c14c8d9d1b4234340ea8d2d00d633ac099819900d20f944e44041805a26bc0ef8a7100562b6456b82991b3a36846868be70b762b6c26f8d65086e01045a6844d11aa01840038ad9005a2f9c56d8437135e16ec5108d6515ae137c14c8d0f1a1a1d343a98d9d089a23540558bc512f2118a030c2e90dbe2d845728d2d019a01ac01d83e5041a2702020cbe715b610dc4d785bb1aca2b5c26f8a7115ba28cc509871f111a128c3d08ad503f634b436f8b0b049a067a01dc06d00ce08a42dc8c1e805b001c2bd81df00762b7456c8ad702e2272c505804114fe2b5401685e50c0a1f043b9877500c220fc56a8add133e103a030cad900762b740ef8ad50bca2b5c0b8802d15b637f401c843703aa021c0448910808323544458ae08077001c01d88d5178a2b8201dc03b14e22b8201dc33503be00ac0308adb15b22b5c0b882991a1e34343a687531396282c46a807100820fcc03980b30b2e10fc01d4073834e2b82020cd0f1a1a2b643a9874d00c22b6c03888d503be2b5c0b8802b0532272c50583f30af60bf453f828b05862b5457080f9101a069c483859701aa010428680210c2501c64be897708c5018656c8ad702e200ac14c8d9d1b42136401c832109462b844d78a7111aa077c038806110f222ec6d482e91a5a01ac3d183e5041a356a030c32111aa2b6456b817105322b8453884d9135e00e4251802b1b3a3684039807115b22b5c5708a71064200e426c8d0f1a1a00841c783b300c21402039cd2d00d601a41f285470a8a110401d40718642235456c8ad702e22b8453884d9135e00e425189cb141626042228069046e34b41c7806080d32b844058c870f45018646a8d01069101060ea8ad7016605c40158d0d19d600ec0cb81110081014e56d8a0105e60e3c1a94041811a2b5c14c803b087e033201dcad70532343c68681dd03b237842b78292806300a4571811100c637841f0402d85861f9c1434007800e2b62006c839001a0daa012cc77057100361388dbc800f009401481eb053601a456a85770176001c56d8437007600c404080610c5e18d45718551001a289401680750dbe01042a08052808300a4015829b03d60094018808115c615440068a25005a2b5c0ce800715b610dc2bb83570dbe0104003800d144a02040148adb086e1b7c1ab8ae115ae00c4030809d15c615442bb806915aa00ec0f588cd0176009413d816b02de1574563839511aa29c40424041970e0a5c54e82c10e0e2d84083806b010e14ec06f80cc805b028c13d855e801b01840348ad50c6a18bc04085770052001c56d803b086e00b40f588cd01762b84012829b001a04f409f85d913fe306c06180c9092602346118e4d12221f2433285af0bfa1c1456e8e1100e500360148577005a07ac4668ae1004a0104014800715b610dc2bb807115c201a456a80610c5e003411b880b07e60204014802b053626bc5388d5b180e04cc5f6404195ba2e0a006c00715b600a40f58577119a00940348ad500fe2b7418f8ad7010200a40038adb086e2b84012806915aa0034332868f011229c404389af00f50036006806915aa018431a8ae1004a00b42d78b97156e0242006c00d00c201a456a863515c200944fa809117e606aa006c06115c601a456a8635001a001c56d802d005207ac2bb88cd01762b842e680550bbe01042d7887d18ca07845634091800e2b6c014843515c60c240308551010210dc0f58577119a00940348ad5083e32a420183c5012201541b3835709b6071c61c860f15f50246006884115c602040038adb16ce09840f04075865a0c7c3194061810215dc0348ad50052001c56d803b086e009414d8061144a2b5c03a832b015a05bc04386e480eb2b840308ad71742288450e8ae3000e2b6c006802500d215dc56a8029007616d403a84370176092c43e8a7103c222dc10d83f70a3a00043348ab7001212146a1820105d21ab40e48c9880c32b8c0038adb00d215dc56a80290076020405d8ae100c202d403089271256001c56d802500d215dc56a8029007616d4040843703d6) (ReplayFast.packedGroup 6 0x26bc55b80c70ee61dd45f9804b072a0d5c51280e280973554036805301e603dc0568d33018e1dcc3ba8bf319d20b3c16686e315ba26bc55b8ae3041207b44738bc5151215540148e1101c21b84726869d14e2351c02480ed1dba2b6c01c8257086e0c7c3778dfb1de22b6467c85bb1442012c6f38945062231c41b589a10682041c1678de7128a1b840788c631bde35246de8a391a6e39ac44080e90ac2021c363410795aa30f468f4101811a22540ef822281fb02b40468019161e020c17483e5101103de4d78deb15b103ce57089af00a603b40798deb15b103ce0368add15c226bc55b8ae315ae03cc104802100460074029802915b60c7c21b838f0072269462c8d1b0dbe0ba451288e714e22f140638d5b1422070c3d98c6681e726bc55b885d10b6255c3528a7081db0a6c014405380a62b5a072c55b00f20a92071ca111afe2852036cae1156e2b5c029860915b100c6036803081bf001c11540a7886e029a03aca8d0c55006e00d807481b32a344c640d793a62b8206ac55117a5032e14d80cc805b2ac401640c994422122063caaf199103160158b68818700ac6754091969202441ad40bb805634cc37a40b995b2249c49483f305c228b40aa40b585a2255420f40b3964a1812015c02b005102b60158028815734dc045409b95aa266431a85b70d4e0b0c26a409185d22cd2045ce630dc234aa044c02915b6111418f8d82810b0234042407f934a01d600c801d0b6501ce17481b680d31fd41b0405f9c9a1b84665405380a61fc4014405380a626bc5704053805201d40158dfd00fe2b6c21b8ca1011207b467a85b915c62acc4738cf102e201d456d84d900fe2b8c029805f0af62afa029c02900ea37f403f8adb086e328457180890eda07b4039809d0ab609140a08235010e0f8436a84eb0552017c01c8ad9178e2b543f3866908ee125c0338cbb1332110c034838100a6086a044cae300ea01fc0148adb086e328401584d91bfa001c55988e700be05c404489bf14b616e40ef8cf4811315ec55f4085855204c42ce8895008d02062e2837280ff2f1c56a80730c6a2b645e38ad50fce19a456e807f010201fc5e38ad515b22b742f287e70b9a1c4c38b88550cd902064298ad515ba17944cd8b890f3e073c0b1407f95b228cc56e4075978e2b54262407395b22f1c039877300ea25442da844a80eb2b8401480730ec20aa403f859d011e01d409881ed04a214e42dc846104fe1dd456c8bc715aa1f9c334869301ca252c4a485b515321ab42428885035207443d4407f805201cc15487750ee62b645e3870b15ba2b543f38669133214bc3568adb09b210dc01c82c9010e044c0664075805201cc3b082a90eea1dcc0f68ad9178e1c2c56e8ad50b3e14bc1a58dfd183a0f9405c4073800e239c04b8ae080e307b43b68c3680d305d454d405f80be0cd456e8029082a2b8c56c870b03c6333202fcae3013a0cf420a833f0052017c36a888680cf033435e80c280c304040664053882210242c680c3019a027435e84ec8083006400f802100d500b64d7813a804b3bc4027400d95ae00a4006857f1562014c01283b9077a21046084025801a15fc014802515b62b644e58041005a014c2198a0b1246251c1688add146625ca029c025005200ac0068aa7153e2b6456b802d0c26021c16b8adb053634344038061031a062c0298adb100e2a9c54f8d0f1a1a1d343a985b9148e29a440e89c70c06032c4638181065d014e033808b00a5019e46a8d5a80c300a40068ab115ae15fc608402d80522b5c006857f156230446878d0d15b21d340068a9f154e1d4c0168711004a2b6c570880d00ce16e40148ad70536063446a8d5a805b2b840348ad7005a05ac030406980ce00a456c8ad71a1e34343a681dd0ea600342bf817103be080c4908aa115522f1c1608ad500d215142a382950502271c0388499150618bc4778041123a246c16889d715b901c603380690a8a00342bf8ad915ae05c40ef8d0f1a1a0774014804112420b042a38295086602345e382030f920a6c49182d101ae06f4063406995b22b5c0208bc7001a05c4014857f03be080c5548aa10f921eec57080670b72343c686874d0ea6009456d871111aa1efc58a817d0336143424080ec80cf2b8456c8d0f1a1a1d343a9800d14e22a7c5538711001a2e940128adb101a288c62d8029053600ac0ef822111aa31a2016c04100522b640128adb001a15fc5d28061005a1c7c6d5830a80c30034558802915ae15fc60840539282271a020caaf001900ee778804e806f15fc5588c00804b00a4006857f156200940f38b0315ad00960068ab1005210dc14d857f0076077c0068025156200a421b829b0afe30041468ad90586233456b803909de15640b7832d16160c7c1df86ff006e038c491403b80760cb451f8b0b063e0a3456c82c3119a2b5c01c88971b4a00da01dc03b004a23540068ab1154e2a7c0148437053600ac2bf8d0f1a1a107c0ef828d15b2042450589cb0e9a0e6456b80390316063c0208ad71a1e34340ee857f0b7229a41588227138e0a0461c40419ab60904174808f13920b6c2a9403b801a2ac4014829b0afe077c144402d82de2b5a012caaf001b00a457088d500c2001c56c8d0f1a1a1d343a98bc5001a25f44bb8462801b00b40038bc50aaa207c030898100820cb44d781df14e2)) (q (ReplayFast.packedGroup 6 0x4f456e8e11108e03846fd86ef1cc60cb4018802b1a66077c6b88017072a0e4409485550d9e31dc2d382cd0dc630fc63880e30dc204ec53881b503622b5c00d82c305660b04413805301b239340848a3b068239ac440801f13e201cc45d401f95b22b5476e8ae101d233bc5da85d906b9006e0148039071e0e540ef855f0aba0dc403180870195005e0078bf310ba211c1968ae1022604ec53881b705d2346c56b400f92ba00a421b8ae114e200a40ef8add002e0e54015838f003e00a4092812b10ba04b40b48add108e00c4036832d03be005c1ca838f0ab62b84094855515c61b3c56a863513320e441c9824d0042021c00d802915ba38440708e630dde37ec6b8802b1a660cb40ef855515c61b3c63b85a7059a1b8c61f8c7101c63b7416186a71532209c02a80d914722c1c0788341001e151403c8de080370f84031801a80432b544cc8ae30aaa0e441c981df06e209fc2af82c315320084571814104fe155425784a118ce055a010cde10a8e252c1ed401f99ea2b5a00ecedd0ac23bc4074401b8052032c01c8ad6801f00a45708cef018604cc3708ef115c63b747318add1c9a28ec735888101d227c407a800f0ec6086c5f489e10d41005e095806d108e21741968ae1002e29c40148ae102262b8c09280d5023a04b40bc801d05d202c42b581330186007c01a83570036055200fc02915c609340ef86cf003e02dc05f814700aa2b6410d80270135007e0ef86cf0ab608d40148ad513320ba4570824d03be007c0a0855f048a0b0c04f8a990142008417d8a251aca2d24177402195c229c4014812503be0a6c015812d0e72070c2b5817902d224dc0998237162e305a00ec02915ba077c587835b1a361b3c0178ad5133200740148031004600844e285b100aa30ec2098378803b007413f855f114e0b0c02a8c6702ae0c3200ec029049a08d40618077043604d4181813900ba016a00bc02915ba09345708ae3002e00740118021060216c46cc80cf06b600bc53880d5017a051c10d8411150d005e5708ae3029600a45708ae3049a2b7401581df053600d401c802f1aca156c0948555013a1b3c035823515aa16e413b80c3133218d4099876302b6005c18181350c96016a0adc21b18ea0bfc5ab414b86b60d5c1748a250296006c0aa8a708227044c0144157860a117a0aac0290006289417481250056077c14d812d0e72070c2b5817902d204cc49b8237182e023411083e4829700a4570802b03be0a6c2ad8129013a01ac11a85b90db2030a04ec55515c6077c13f81411632092424f824515aa0b0c182809d1332117c633412b935e2b82053c02915c2288c05341058256049c4dd867a816711bc08240138052004c00b81e7016505264d782c514661f720a2cae1135e36c20a1cbdb005100460148011002e0cf441a40c1853600a204ccc550cfe156c04c82bf07c1001e00380c0815b001c0564025800e0092036c00700d900b6003802c809f001c0274097800e025a02cc00700b1037600380dc80af001c02b40e9800e03a201dc007007501260038048820b001c082413f800e0a7209ec00705b10436003810c8277001c6e34137800e3542098c0070d4904be0038502825b001c65b4129800e2f12091c007103d031e00380c6823f001c5ff411d800e2bca08dc007152d0466003888a81bf2ba406f4113944a35941ab410b8eaa1cc408a41099c9a20e408b40f19cc60af2077cadb15ba0c845c840859a66351c12b808481d72b7470880d081cb02341d083a517b22eec07240df863a03c2068cadb1bf6116204ac4a9012a03441c540c981de03aa018c03115c1030673186e100b100c6003803080370b444cc801b15a900c601887c1018d00060008ad6815b2ac44d78a7102150006003802b00022b5408c88d500520aa456d80ad012e2b82000c0290002001c46a802b055202b404b8ae0815b00a404381ed04a62b844d78dc480cf1ed406f4001800e046c56d80ad023200a41548087086e00e446a8ae1012e000446a8ab1135e025c24e87730eea164419c8ad8800307b43e08add190a0c7c099812f0002235457080970f8200a40338ae10192235404b87c10eea1dcc5588bc5151226bc02485b90052121417c8805143a147454a83e51ab6260c56c4001912e03046af811300022b64347810880cf021c033868f15b1046e01480ad0552010457081ed03ca235404b4119805200e415484371879045e3708dc0822b398c0714109890a025a025cce9009503de713886501ed041e2bf828c820305ec0bc86a681ef389c431814481e71b8464040ab9c9a02aa06fca3901bd03c673585c681db2c1c15e40e3875a1b8206ccd47141d02164a2804280db216c03680d880eb26bc511828f0f7a150c242406d824a047c03a405395b6111401c8a01015a0aa42cb805319122d242ad807915d5014e26d8d2e8097034c52740439b7a00346a4403195c22b5c02588e700da2b7401480f300a603dc05680ed15b600e421b831f135e2b8c55b808d006232241ca8a2509b61374071885d10b6121408080cd0086045c2298388806301b456e802900a603cc07b8adb063e10dc05680ed135e2adc4738085011a355401c855b046a04040f680f10b2e01e45128357072600c406640f1956e1dcc3ba8bf30b762b62025ce63005201b402980f715b600e421b8add063e) (ReplayFast.packedGroup 6 0x2b400089af119a2ac404b8ef11a8e15843ba8773128a19ec1888e110b4a31c408a82eb01d22f5c08b80d11c9a050c1ec808915ad00160148007003e2b643f38adb063e10dc0ef8ae10afe15ec13e80ad000226bc38c8a7111aa1ffc57180d50eea1dcc3e0855f0cf608d41b880050602044c3dc89a5070e163c189817f0d4e17d457d8bb5038e08da003cae115c6001c2bf8ef1006223540914007801e00a401e8ad515c6001c180855b060a2b6c18f8437128e03e446a82cb0082077c2cd8ad6808300740224007800e012c01480070536077c2bf828d046608ec11f8ad90056300438f8d7115b610dc18f80b5007a2b5431c87ed1a661bd463b8827096a30fc7318009153e010402984eb0996127a029c00f0052006c46a8adb086e251c56c87ed1bf600543aa8edd15c229c4370801d1de2046c72680570f1e18c4075404b95c22354091404195aa2b8456c8cef13ba344a00ec0290056077c14d808d07ae0892003c00f00522b6c18f84370056077c14d8ae1000e15fc4a389af003a077c2cd8ad6803b011404683d702860f3402080a5169a3494259863a800f00a40ef8ef100623004003817115ad001e007802900360a6c0ef828d058635c446a803d15aa2b6c21b831f01f2251c56c88cd15c226bc76e802b1a661bd463b8827096a30fc6fd80150dde036408582eb0e621d5400e811900820f5c7268109000e2f5c677803b0bb2022c0808a3b0cf606c431840458052006c6b8802b1dba34cc67c86f5007a31dc41384b5187e37ec56d80150dde036408582eb001a39340848bd70076022c0258120806300ac01e8c77104e35c469980d90dea12d461f857b0ad2007456b8029010e37ec398830915b600543aa831f086e077c14d8edd15c200e40668111021e02a40298e4d000d0076014801b1dba35c40158d3319f21bd401e8c77104e12d461f8dfb15b6005437780d902160bac3988e63001a00745eb803101d900f60148adb063e10dc0ef8ae115b22cc4596845511ee1c7c46a857f135e29c4571812301aa30dc0a9837102261ee42fe85b0806329045278ce901a5009600780291ae60ef45924023956223540118ae1135e04643ba8773004a0b4c33d8ad8804b00a45718ab111aa04644d78a7101aa01c43b987750002115456c87191b4e113456d843700fe0dc408987b880472b8419a88d51562115400f89af14e20464094813715c607b43ba87730aaa13ac56c87190fce008c0128045007a0c1424f8331006100f60148adb086e12ec38c88d5156204a42aa81190ee61dd40f68ae3026e29c44d780550bca267c519849d0b22305401e813080ab00a456d8c3701de0262022c029003e2ac419a88d502321dd43b98ae315b226bc5388023026e04a42aa81ed186e13ac22a8cdb18da009c0188305060227441d883ed06e62ca46b7403181921d5c04a402f956204643ba877318da274404083b0804f2ac446a81190eea1dcc6368a71135e029a012c00f00522354094845509fe320c06d89810f7e2b6c1568cfd121e242c4848a2318da0ec40a7814d011e1a1c08180c10cd5008e0078029066a132464180db15b631b4053401f803e2b5c5e38ad4803f000400f8ae0800f006c037800680431b54571401f95aa2b8c46a8a71156204644d78de503da1dd43b98071003e113456c401f95c62b6401489af156202b40228ad50e32369c33d8adb086e0dc468f8113125d006e746800f955e2b84014800f00622b6400f871f165a266456a400f80522b840128adb086e00844d788dd001e077c14d8ad90b7628946b28ad7003e233438f87a10832028c56a81130dbe006c049401f8052007c0188d7103be02ec0158021023e1b8c61f8d3310220d1c0128dfb0eaa39340068cf9135e003c56c85bb19d20b3c6f380d910723bc45718edd15b610dc46e81290aaa284c3828d7b09f6044c56e8a3b072a1b3c63b80d3149e35d4011402580420c5c56c40239c9a1fd473186e10d3a03c402f80690682013a010c03103be166c56b401f95b200a400f8add0866008c56d802115c235ec063873515ae06d401c80650ab10086018802115ad008e00f8add004600a4018801f15ba009409381250415009656a8b31062e2b82011cae109d2052200fc03103be003c00f8adb15c22f9c2cd8ad6803f2b8401484450056023400781df053626bc00f803100521fc456b401f803e16ec020844d010500863f88028803f00a42dd83e51699006e32a8b72801f239c014800f10a62b74708884701c22b6c42d885d003e3934018802b1a66077c0068d7115c23b7400d81290aaa2b8c67c86f51de233a437182cf187e379c07580d901e628ec0ac83411cc61b847358881004a037402f8d75149e034c15a8c76801f003c4298add09d62b8a00fc01f001e0cb4429884715ba00a456d8445005602340ef829b15c226bc538802100522b844d78adb088a00c414d802b03be165c2a383e50a3a24bc01180e715ae346c65783911bc20a42011c02915b611141f2835500722b5a010c0a504422f3c099809100722b5a00fc02900620a6c01581df0b2e003c19684c310a6211c26384b715ba2b6c14384f116a20acc2f38ad6801f214c007401b951a02ca007c00f108e2b6a00bc029053600ac0ef859705820acc0728547171d003e014843700523bc45718edd15c221740078bf310b6))) (q (q (ReplayFast.packedGroup 5 0x1e0158d32800b0004707400395ba00060058ad7005200145708a7111aa0a6c00080030066001c3498d5b03b60fca005c00f005200142bd8001067636ac0108ad6800f00a4002800115b610dc650400580522b645718ae114e226bc000829b03be001438f88cd0e3a1c545c0803716262b5c2268033000e288c228880d1452300c099803f00a2101c0658a9315c9001e0148ad9000a0a6c38f8ae114e21c7438a8b13135e077c01b800115ae00cc226801900062b6c21b8b0f00f603f417483f31ab50016014802b03be0a6c5708a71135e0004001800515c229c44d78a2308a2035c09980070afe00a400788d515c2203401581df053629c4000800307e61efc6348947009a0f642e1400780522b844d78a2308a2235453880d7101a0a6c0008003197a150c08c884b0a2a0fcc3df8c69120e25fc026400595b610dc18f8395006a2c3c46a811305d2070c2b5813307e631a46ad83e50441000656b80290dc2000457089af119629c40a28133018612cc2b088d5144620340158d3300161bd40ef829b15b2398c002857f0af615a42b887ff027e16ec03a8ef10dc62b8c41e884b108a35c47088c3f068e169400a804719262c5c1f283dd060209bc18d4005801e00a473186e100022b844d78a71028a04cc061856111aa077c67c8ad9119a00140b8816f02d6102c6d58e4d002231dc413800719d2034a002c02900022b8453888d5135e232c51181db101a077c56c8c0104ba00dc00f87e7012e04bc22687c100ea319c0028027162a31a407c802f122a01f200ac01b15b216ec76e8e4d01ee2e6c02c886f15a10046014802311ed001e014801b005634cc37a84b515b23bc40ef88cd15c226bc0058257001a3b7455c8311068e169402b81af058e02140168d70800b003c014857b066a2b845388001101a00ac0ef829b002225bc1ec801d004a04cc3b58253052615ac2598231045a26fc5174001801e00a40038ab103be001456c88cd15c226bc56d8437128e23bc18f841f02321dd43b9800114660da42c8811314350006007801b0052001c5588ae115b610dc002894711de0464000800f0052001c3e08adb063e10dc002801f15b2320c3f3829b15c233bc0578ad6800300040188e4d063e3bc46fd80150056095c6998cf90dea320c63b8827096a00b46a3894506221d543778edd1c2231c408a82eb01d6045c5eb8c9b021a289c0458a3b008633a40694031801e00a456d84370f3a0c7c21689470056077c14d808d018a06941eb8143068a0a92000c0290036003c0158d330dea2b6c21b831f000a320c63b8827096a251c47780071bf60054377825703be0a6c76e8ae115b2) (ReplayFast.packedGroup 4 0x2b84001802903be0a6c53889af024628a45098de50bfa30dc0a98adb065a28946b286df0b31001600380290002000c00d8005001e2354731829b0022023406281df017620446b88ad515c63bc400582c3051a041c26a85690ae22b6451980090e3e1fb43ef86e3187e07f45708edd14e226bc0248a29142637942fe8b1d1bf60cb42af801300522b6c21b8d6500c2044a009c8c11e0a019a005c00315aa267c00788d5002600a4000800315aa267c00788d503be2b6451985e5002a000400380050036000c13c8ad90e3e003c3708e631ae202ec63b882701f612d461f82670f6a004400b88d515c23b7453889af05d6102c6fd8a3901da2f5c01d80df19d2002a00acc01006e2b8424e89af0ffe339408081510cf606c4604401395c200a40ef829b051a1ffc56c8029000626bc26a81df0536041c56a8a330bca1c7c080867b19ed003e00780290022077c009857b0c0a06142668834802300a40008003000e001400d8ef115c61b8446a8e631c9a077c05d800d1ae22b5c67487f1059e2b6467c8de7146603ec25a869d187e291408b8bd706da2b840278a71135e022c07f800b0afe28a40918de51bf6293c51c80d3015607a463b400b8052000c0038ad9146633e40ef829b001a35c447b828d119a2b5463b82c301a626f4527878f0235)) (q (ReplayFast.packedGroup 3 0x642e5800117f5008e002809715c1008656d801d15b1007e61e8028803b000c0028cdb15c1006e0388004801300246f24019801204c4002401795c212740014015807200a2009c9af15c100465198002801f0aa4014400d886e00a2005cae10006001400088d515b22b543f38097093a28cc3b98c1519c900265708a70800f2ac4002c0070052000c00281df053635c446a8ad91466002406c800b0afe041c54f8aa711ee2334161850915aa208431881bb01721e42005c007000a35c400480d911aa048c570400999f200346f38ce9059d001656c80290006001447b857f165a003c46a8011011a10cc519871f15c6) (ReplayFast.packedGroup 2 0xad9000a0024000800b11aa0032000c0070002041400140058002004c0028b010005003600980070031002e42b800280131c64002400795620012000cad9003a002c56b8ad9000e008446a8ae3002a003c006801f09b20ca41ab80130046005c00880090036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8084000a000000000100000000000000000100840000008a0400004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8084000a000000000100000000000000000100840000008a0400004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8084000a000000000100000000000000000100840000008a0400004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 46, 53, 55, 59, 86, 91, 100, 172, 213, 215, 230, 235, 243] 0x8084000a000000000100000000000000000100840000008a0400004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
