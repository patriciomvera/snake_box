import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1857032aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2981b) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19222443885) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1c43786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x202304588a1)) (.fork (leaf 0x1c619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23bc768d1)) (.fork (leaf 0x16e25c43817) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc34859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5b036)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1be1842f857) (leaf 0xb0559232))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1a625c4a893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ce2a453827) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232462849)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1141df)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742681d) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c648a9)) (.fork (leaf 0x19a2744688b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1e238468851)) (.fork (leaf 0xe21bc34851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023f47a8ed)) (.fork (leaf 0x16a2b452885) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ca32462885)) (.fork (leaf 0xee1a433863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1201c02803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c21842f851) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16a25449885) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfe1e43b837) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1da334658c5)) (.fork (leaf 0xe21b43582d) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a45c879)) (.fork (leaf 0x1c23045089d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234450861)) (.fork (leaf 0x14624c42883) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x2b3)) (leaf 0x1722dc54899)) (.fork (leaf 0xfa1842e85b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1a233464851)) (.fork (leaf 0xfe1c43784f) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1181fb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x400608be1782e058040)) (.fork (leaf 0xd219431845) (leaf 0xbe57523a))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23b4688b1)) (.fork (leaf 0x14226444819) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1f43d86b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf3)) (.fork (leaf 0x1622bc5388f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be1fc2f857) (leaf 0x11a884))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a62cc4d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1f23d4748d9)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746c861)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x14226410819)) (.fork (leaf 0x1722d452835) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23c4748a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21a428831) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744d81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fe3846f8db)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb21240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x118a2f)) (.fork (leaf 0x1c218428821) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1aa2744a885) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f236464899)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023f4788e1)) (.fork (leaf 0x1762b45582b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3344684d)) (.fork (leaf 0x1da1f43886d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c62ac528a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xc216424819) (leaf 0xc216428849)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1578fe)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb614c2581b) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1922a444885) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1e2384688cf)) (.fork (leaf 0xfe1c437867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15229451885) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1c619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc58871)) (.fork (leaf 0x1b22644b819) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f21e43a869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3)) (.fork (leaf 0x1622b44682d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1be1fc3085f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a626c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21a424829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23dc74879)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1322540c815)) (.fork (leaf 0x16a2cc52835) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1f22e454899)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a27446885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e21c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1ca2d452885) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca33462845)) (.fork (leaf 0xde19c31827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d43685d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x11221404805)) (.fork (leaf 0x1e2304588a9) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1c21842e821) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2644a885) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc708c1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c230450899) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ca38c51863)) (.fork (leaf 0x3105209411822042804) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ee2dc59837) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2bb)) (leaf 0x1822e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19623c45883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1c43782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x16a2a452885) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19431825) (leaf 0xc057923a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x17e2bc5388f) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1c21842f85d) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13225449885) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c64899)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622a444829) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b63346584b)) (.fork (leaf 0xde1ac3182b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d45c879)) (.fork (leaf 0x1c23045089f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1c236468861)) (.fork (leaf 0x14621c42883) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1c628c31823)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1be1842f85b) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23a454869)) (.fork (leaf 0x1a22444788d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16e2a453887) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c43847)) (.fork (leaf 0xf21c434865) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xb215429845) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822fc50841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x11c888))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e2644b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ba36c698cb)) (.fork (leaf 0x10c177) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762ac4582b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1c62cc538a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x1da394718a5)) (.fork (leaf 0x18e23c44887) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf216424819) (leaf 0xe21b42884d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf617c2d853) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15226444885) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x20230458841)) (.fork (leaf 0x1c619431823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1422644b895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f636c698cb)) (.fork (leaf 0x1f21e43b859) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x60040)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be1842f84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a625449883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0x12689c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1d22a4538a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21c434829) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6e8d9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xea15429845) (leaf 0x3a06c0a813)) (.fork (leaf 0x16e2cc49833) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1f23045c8a9)) (.fork (leaf 0xfa1842e81d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc28831) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1ca2b452885) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1aa33462885)) (.fork (leaf 0xee1bc33863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x3205404805)) (.fork (leaf 0x1822c456831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xc21742c851) (leaf 0x11b886))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1b235464899)) (.fork (leaf 0xf21dc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1da3346584d)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0599244))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce39471863)) (.fork (leaf 0x14621441803) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x2b7)) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15623c4688b) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c234466891)) (.fork (leaf 0x1de1fc3886f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xea1b432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1b226444819) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213424811) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2e851) (leaf 0xb4561234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1d22e4588a9) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61bc35863) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1c237468861)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc21741081d)) (.fork (leaf 0x16a2944a835) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfe1842f85b) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23a4648a9)) (.fork (leaf 0x11518d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235469895)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae32463847)) (.fork (leaf 0xf21a433849) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11e22c0780b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1822fc58841)) (.fork (leaf 0x380400610bc16028020) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1f23644c859)) (.fork (leaf 0x106a0b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f4708c1)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1c43684d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1c629451883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411822042882) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x158880)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x19231444885))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de39c718a7)) (.fork (leaf 0x1922a448889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10b13f) (leaf 0x10f1fb)) (.fork (leaf 0x15a29451885) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x400608be1782c050040)) (.fork (leaf 0xda1a432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1b22644a819) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1f21e434859) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427849) (leaf 0x6604c)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be1fc2f85b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ea1e43a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce12423807) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a424829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f23dc6c879)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1c237c68861)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13225c0c817)) (.fork (leaf 0x16a2cc4a835) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a81d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d2394648a9)) (.fork (leaf 0x13a2344280d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c436851) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1161a5) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x9a11406805)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1101bf)) (.fork (leaf 0x1c21842c851) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23846c899)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x128820))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023f47c8e1)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1c43684d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1c230450891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce38c51863)) (.fork (leaf 0x3105209411021441004) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xa213424845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2bf)) (leaf 0x1722d454899)) (.fork (leaf 0xc21742a81d) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13a23445885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1c234464851)) (.fork (leaf 0xe21bc36869) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2a452825) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x19a32462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a26c4981b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1822c4578a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2c821) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a25449885) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1e43b867) (leaf 0x12781e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d63346584b)) (.fork (leaf 0xd618c2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e45c879)) (.fork (leaf 0x1822844e899) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c236450861)) (.fork (leaf 0x14622c42883) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xe21a418829)) (.fork (leaf 0x17e2dc598a7) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1f62ec5989b)) (.fork (leaf 0xfe1842f857) (leaf 0x119802))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1622844888f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea35469895)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16e2a453827) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21a432829) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1181f7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fe37c4f85f)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215429815) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e4588a1)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x114a27)) (.fork (leaf 0x16e25c49817) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc3a859) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x42004)) (.fork (leaf 0x1da2c4568ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea394718a5)) (.fork (leaf 0x18e23c43883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x15687c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2984b) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19224444885) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1822c450841)) (.fork (leaf 0x1c61ac32863) (leaf 0xbc571238))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1f21e43b869) (leaf 0x129822))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfe1842f84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a626c4a893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x12681c))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1622a4538a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21c434849) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1ba2744681d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xba15429815) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2cc51893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1822e454899)) (.fork (leaf 0x1ba1842e84d) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc34831) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x19231442845)) (.fork (leaf 0xd219c31827) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762744d81b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1fa1f43d875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214424811) (leaf 0x10a20c02803)) (.fork (leaf 0x1e2304588ad) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c21842f821) (leaf 0x11b806))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13a2644a885) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23645c879)) (.fork (leaf 0x1822844e821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x12621441803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe21b41882d)) (.fork (leaf 0x16e2cc53897) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2b5)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742d81d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1c43782f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15a2a452885) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219431825) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22844c819) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7f07e)) (.fork (leaf 0x17e2c45788f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2e859) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622a452829) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac3182b) (leaf 0x121892))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23d474879)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1c2374688a1)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xc217c2d84f) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e21c428831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15229c51827) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ae32463887)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459833) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc588a1)) (.fork (leaf 0x380400610b816028020) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1131ed)) (.fork (leaf 0x13a25442815) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f236464859)) (.fork (leaf 0x105177) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f4788c1)) (.fork (leaf 0x1d62b45582b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62cc528a3) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xe21a428849)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x18c7112ae)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf616c2981b) (leaf 0x15229444885))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c718c7)) (.fork (leaf 0x15222442809) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10613f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1c61ac31823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b22844c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f21e43a859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x64048)) (.fork (leaf 0x15a2944682d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be1842f81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1a625c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1d22c4548a7) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1d21c434849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6c861)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2d459895) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x17e2ec598ab)) (.fork (leaf 0xba1542681d) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a27446885) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ae34c49853)) (.fork (leaf 0xe21b434851) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x19a31442845)) (.fork (leaf 0xee19c31827) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5a09406805)) (.fork (leaf 0x1822c454831) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xc216428821) (leaf 0xb8569236))) (.fork (.fork (leaf 0x105133) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2644a885) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c236464899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1762b4558a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43282d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1822844c821) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d639c71863)) (.fork (leaf 0x3105209411821441004) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215424819) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x17e2dc53897) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2bd)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfa1842e855) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1962ac4788b) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2384688c9)) (.fork (leaf 0x108a0f) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x19a32462885)) (.fork (leaf 0xca18c22825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1762744d893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea053e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc217c2c851) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x108175) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d22c454829) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d63346588b)) (.fork (leaf 0xf61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e474879)) (.fork (leaf 0x1422744c891) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x2023846c861)) (.fork (leaf 0x10e21441803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x15229c14827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14224447889) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a432849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1422744681d) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12223c0880f)) (.fork (leaf 0x16a2cc51893) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023045f841)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c629c51883) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea394718c5)) (.fork (leaf 0x14e23c43883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2981b) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d239c718a7)) (.fork (leaf 0x19226444885) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1c43786b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x20230450841)) (.fork (leaf 0x1c61ac33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc68871)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d434859) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x43)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe1842f81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a62cc4a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432855) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x15229c52829) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1d21e438869) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a624c29813)) (.fork (leaf 0x1762cc51893) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1f23045c899)) (.fork (leaf 0x1ba1f43085d) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1e21c437851) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15a29442825) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ca33462885)) (.fork (leaf 0xde19c31847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17626c4981b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe218428811) (leaf 0x9211404805)) (.fork (leaf 0x1822c454891) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c21842e851) (leaf 0xb7567236))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x2023fc788c1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1c436865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1822844c891) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1d639471863)) (.fork (leaf 0x12a22442883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2dc59897) (leaf 0x173ee05be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11404805) (leaf 0x2b9)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23c4748e7)) (.fork (leaf 0x15623c45883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234466851)) (.fork (leaf 0x1de1c43784f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x15a2a452825) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1aa334648c5)) (.fork (leaf 0xea19431845) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xc217c2e821) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19214424809) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1d22c454889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1b63346588b)) (.fork (leaf 0xde1ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d46c879)) (.fork (leaf 0x1822844f899) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1c2364688a1)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2d452835) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 34, 66] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a464869)) (.fork (leaf 0x1622444788d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ce32463847)) (.fork (leaf 0xf21a433829) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422744a81d) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2023045f8a1)) (.fork (leaf 0x380400610bc17028020) (leaf 0x11c808))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1be3746d8d3)) (.fork (leaf 0x108177) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762ac5182b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1c43682d) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1c62ac538a3) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1da394718c5)) (.fork (leaf 0x12e23c44887) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xc21742884d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x18ff182b0)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xc21742d84d) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1922a44c889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464891)) (.fork (leaf 0x1de1c437867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10ca17) (leaf 0x110a1f)) (.fork (leaf 0x16a29451885) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x400608be1782e050040)) (.fork (leaf 0xea1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23b474871)) (.fork (leaf 0x1b22844c889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x73)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1a626c49883) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc5c879)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1c23746c8a1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc216410819)) (.fork (leaf 0x1ea2d459835) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 63 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23c4748c9)) (.fork (leaf 0x19a2b446885) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e21c436831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x19e32463847)) (.fork (leaf 0xf21c434867) (leaf 0xc458123c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11e21c07807)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1171bf)) (.fork (leaf 0x1c21842c821) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3b45686d)) (.fork (leaf 0x16a2744a885) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f23846c859)) (.fork (leaf 0xee19c2b837) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1c43682d) (leaf 0xd259d244))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c629c528a3) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d638c51863)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x19231c24847)) (.fork (leaf 0x17e2dc53837) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x63e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1842e84d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e234464851)) (.fork (leaf 0xe21bc36851) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ca2a452885) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1aa32462885)) (.fork (leaf 0xde1a433863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1762744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1822c4568a9) (leaf 0x1546a1540)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xc217c28821) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1e43b857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19a32c4584b)) (.fork (leaf 0xe21b43584d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a46c879)) (.fork (leaf 0x1822844e891) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x20238468861)) (.fork (leaf 0x11621441803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x15a2ac1682b)) (.fork (leaf 0x17e2dc59897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(finish h)⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x119882))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x340580a012223044010) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1ce2a453887) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b2344648c7)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a2544681d) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x15e23c1780f)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822e450841)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1f21e43b875) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x4e01c)) (.fork (leaf 0x1622b45582d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1da1f43682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x18e29c47887) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1b634c2d853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe017837186ce3332017c36d005f00bc65e436d86d20db61b68cac86d30da41b8c36f192d0da61b2836986d232121b2c32b06cb0d94635432b98c60cae1958c6486c70d8c688401380260dc61b5837186ce0dc6017837186da0dc61b7837186d20dc669283719a4e0dc6688837180560dc6684837183020dc6677837199ba0dc66668371997a0dc66568371992e0dc6641836398ee0d8e5d98c78830334440c0cce103032f24671402b9a2200ae67b802b979a33e2009c01300570db4015c02f00570dac015c36700570dbc015c36500573434015cd0f005733dc015ccf900570604015cc97005732b4015ccbd00573334015ccdd005733bc015ccf100573384015ccdb0057332c015ccbb005732a4015cc95005700ac1b1cc6b06c731fc1b1c0f518ed00ae631802b805631920c0c36903030d940c0cc83030332140c0cc79030331ac0c0c18118c9004e1b1801386d6004e1b38013805e004e1b6801386de004e1b4801386ca004e1ae801399e6004e67a801399c2004e66e8013999a004e65e80139956004e6568013993e004e64b80139906004e642801398ee004e636801380260dc66278c5486db0dbc1b6c36d19310dbe646836f865e323a1b1c36b06c70d8c66f436b99a20dae0018cd286c70d9c1b1c363199d0d9e6608367866a330a1b1c02f06c70d8c65f402f86e200be1b6802f995e00be658802f993e00be64c802f991a00be0178c8e86c70d8c1b3c37119650d8e1b3836386c632721b3c36b06cf0d9c645436b86de0dae1b58c7486df0dcc1b7c36f18c10dce80e8373a03631321b8c36306e30db464d436386ce0d8e1b18c8886cf0dac1b3c36718e50dae1b7836b86d6317a1b7d01b06df4064625436d86c60db61b48c8686c70d9c1b1c36318e10d9e1b5836786ce31721b5d01906d7405c624436986c60da61b28c6e86c70d9c1b1c36318b50d9e80b8367a02a311a1b2c36306cb0d7462c4363a02a0d8e8098c4486bb404c1aed01118850d667f58359971e3fa2005c00b1da90d460058ed2869f002c768434d80163b3a1a4cecd00172e1c76440098012002e603800a868700241a1cc050015001e00480079806002a002c005000f2ffc0034341800a0d065fe8006867b001419ecbfb000d0cee004833b97b2002a001c00500072f1c00340018002000e5e080028673000419ccbbf00050cde0008337977a000a19ac001066b2eec001432f80020cbe5da800286570004195cbaf00050ca65c8832997122e7a192cb8f064b2e1c5ce431b97120c6e5c88b9a862f2e1c18bcb8f17310c4e525800a862329240054309948e002a181ca4500150bde520800a85a728fc00542d1947a002a167ca3b00150b36509800a8597284400542c7941e002a162ca0d00150b06504800a857f281c00542bb940a002a15bca0300150aae4ff800a855327e400542a793ee002a14fc9f100150a5e005829793d60022149c00b0527279c004429180160a464f2800884cf26240034263930e001a127c985000d09364c1800684972604003424992fa001a123c979000d09164bb8006848725440034241929e001a11fc94d000d08f64a58006847725240034239928e001a11bc945000d08d64a18006846725040034231926a001a117c931000d08b649780068457001c115c927000908a60038229924a0012113c007044f248c002421d9202000a10cc7930005085e3c88002842b1c0400542118dfa002a107c6fb0015083637c800a84171bdc00542098dea002a100c6f3001507fe378800a83fb1bbc00541fb8da6000a0f1c6d10005075e328800683a3193c00341cd8c9a001a0e5c649000d07063238006835f191400341a98c86001a0cec641000d066e31e8002831318ec00141878c32000a0c2c5fd0005060e2fc8002830317dc001417f89b600220bec4d9001105ee26a800882bb134c004415b89a200220acc4cf0011055e255800882ab12a40044153894a00220a8c4a30011053e2508008829b127c0044149893200220a3c4970011051624980088287123c004414180120506245800a827f002409fc489001504d60048135890e002a099c00902671214005412f801204be241800a82530024094c4810015049e20580048243101c002411d880a001208dc401000904661ff8004822f0ff4002410187ae0012069c3d30009033e1e88004818f0f3400240c387960012060c3c5000902ee1e18004816f0efc00240b3800a02ce1da800681630014058c3b3000d02be00280af8762001a056c005015b0ebc00340ab800a02ae1d6800681530014054c3ab000d029e1c38000814b0e0c00040a387020002050c2350001027e1198000813b08c4000409b845e000204cc22d0001025e1158000812b061c0044093830a0022048c1830011023e0c08008811b05fc004408b82fa0022044c15b0001021e0ac8000810b055c000408382a20002040c0af000901fe055800480ef02a40024071814e0012034c0a10009018e04e800080c30264000405f812a000202ec00100bb024c001405b8002016e048800280b3000402cc08f0005011e0008047811a000a01ac001006b021c0014033800200ce042800280630184000402f80ba0002016c05b000100ae0198000805300c40004027805e0002012c02d000100860158000803f00a4000401b804e000200cc0250001) (ReplayFast.packedGroup 6 0x287c57841c782ba071e0be853c80232e4c008cb8100232ab4008cc010023123c008c9610023258c008cb8b002305dc008c04d0023042c008c109002301a4008c37b002303b4008c0e7002309ec008c27f0023076c008c58f00230e7c008c577002300440e3c1c9038f071c267c091099f0b54267c11b099f048423c44c79726131e5c084c7955a131e39d8800896b2e4c25acb81096b2ab420344a78942129e5c984a796b6129e5c084a7955a129e5aa84a6895711e4255cbf708e912a629e84a997f214da253cb5b094f2e04253caad094f129c254c80109531ebc254c329095329dc254ca7b09531314254c53d095329b4254c4ef1665129e5c084a7955a129e16284a7880e0ca2252c19d0fb5128e0ce831a89432e4c250cb5b09432e04250caad09432bcc250cb55094329d4250c2cf094329e4250c4c5094314f4250c4ef1665127e5c0849f9002127e3fd849f8f6208f611e831a893701a41bd44939726124e5ad84939702124e556849395d6124e57684938926126e5c9849b96b6126e5c0849b955a126e5aa849b985e126e5c5849b9472126e24b8490893326c418d449794ea125e53c8495874214da249cb8109272ab4249cb5b09272bb4249caf30923101c248ca1f0651123e5c0848f92ce123e4ad848f8636123e3d8848f8cf21ffa246c40709171cec19444898cfa1ffa243cb93090f2cd4243c9c516a5121618d84859362121657a8b528907287c241ca2b0651120640d8481901212065c2848185be2e0223fc2df08ff0bec1cd447b89de14d2238c5f116f911b655b846d955e11b65c0846d8ada2e4a235c0bf050111a62628469898e11a6307875c88c700fc22ec0c50211113e2a28b32834f069c10d44318b2e10c65848b928857088c213c1e5084707b4192441592de10564b6841592d210560848415809a2e2a206c5d31725102e3bd840b83d2102e194840b86860c921f3c3e708170f7418b44098ba22e4a203cb81080f1cc4203c7af100105b65c2816d82da22220b9c16f02e705cc202c8891709100e807901e86730ce47a5440186723d221ffc3391e8d06060c08e1487fb060470943f3830238421f6c1811c1d0f5e0c08e0c8027004c6d1437186e2363a1eac3711b190f4e1b88d8a87a30dc46c443cf86e2361a19bc3371ad10f3619b8d6687970cdc6b243c9866e358a1e2c3371ac100be0178d56878700bc6aa436d86da34e21e0c36d1a6d0da61b48d02877f0da4680437d86fa339a1dec37d19c90dae1b58cd687770dac66a436786ce331a1dcc36719890d961b28cb686eb0dd465243b786ea328a1b7c36f19250ed61b78c9086570cac63443b38656319a1aec35d18ad0ec61ae8c54875f404462043ad97222c2a1d5cb9115750e7e5c78570867f2e1c19f4269971e09a21cec51f073b170423e439b91222e12011c02316f90ace1598b8087330e841ccc4ef0a690e5616f82b28723206c576438b955a2b9a1c4c0e9071302fc1c4c3e3021d0e1e39983878e820ca21c2c9a116550e0e0718383807604521c0c5070703143c192437f817e0a1a19ccf41067300047a141819c0e060619c8e08805f0db4017cd3d005f00bc0c0437b81d60dee076837b97020dee18b837b8d060dee19e831a86db0da41b6c36d06f500be1b6802f805e342a1b4c37d06d30da4674436d86d20db61b68cec86fb33841becce3019319cc064c0c916f90dee683837b9a3a0dee68f837b805634021b4c36906f70dac66c436986d20dee1b38cc886d30d941b4c36919710d961ba836586ca329a1bacc9f06eb328403dc62d00f701ec5be401386e2004e0098d9086e3360c1b8c33b1b09004e0098371805e0dc61b683719afe0dc66b6837186f20dc61b883759a420dd668483759a160dd667b837599d60dd60798ce086e30cdc1b8c01306e30d941b8c36906e30d9c1b8c36d06e30dac1b8cd7f06e30de41b8cd8106e335a41b8c37706e335541b8cd3b06e30dc41bacca706eb32e41bac37506f733241bdccd919d90de66b783799ada0de65e88d1086ef35bc1bbcd6d06ef350c5eb437586ca0dd61b4837586ce0dd61b583759ade0dd669d83759a7a0dd669583759a3a0dd6683837586e20dd6653837599720dd6664837599b20dd6674837599c61aaa1b8cd2b06e335bc1b8cca10d59004e19b8013802635aa19bcd5d066f0cdc6af401380260dc61b68371805e0dc66ac83719ab60dc66a1837186e20dd667583759a160dd60c083759a760dce694837397a634aa0c0c1811a410dc66a1837199c20dc65e58ce2805f0db4017c02f19e10db61b6837186d6336a1b6c36d06e30d9c665436d86d20db61b68cba80270d94009436986ca0da61b48ca886cb0d941b8c36f19290d961b2837186560dc61ae837198fe0dc6640837198ee0dc663c837198d20dc662a8371989e0dc65d48c508027004c1b8c36906e30db41b8c02f06e30dac1b8c36706e335041b8c18106e334841b8cd3f06e334ac1b8cca906e332ec1b8cccb06e3336c1b8ccf106e3342c1b8cceb06e333b41b8cce306e333641b8ccc906e332e41b8cca706e332843594181805e06061b2818186de06061b4818186da06061b3818186d60606015818183020dc61b1837199de0dc663f83719a120dc664a83719a460dc665483719a0a0dc665d837199d60dc66658cda805f00bc1b8c36b19b9)) (q (ReplayFast.packedGroup 6 0x294c2fbc31111f917c65c085f18f5a17c643288008bcb0bac2f2c2df0bcb0bb42f2cb930bcb2e0c2f2caf716a9178e5c985e395ee178e42b85e396be2d521adc35b1715177e36585df982a1b322edc2e50645174e53b85d394ea0ca2157c2af1701172e53c85cb94f60ca22e3c6990b8f1a7c5cb448b8e62122a2dfc91b0b7f247429a45bd8f3e0c622dacb7d0b6b18ac2d2c89b0bd1167e27785348b2f14a429e448d9702123624688008b0f2db4572458189de086a1fdc97307f70fec5c542ad855a2e021c5cb630715007600e8b7c8afb2e2c2bec89b0afb18242beca350afb242c4614571935612922b7c99f0adf1b84362455b8ab63dc22b6c55b1ee515662ac8fbe8ad7263c2b3c6a10d91156e7b5855b86823db22accfb90ab30d0c7dd44938ede124a2aac4350aab104423c4239970208e642882398f5a08e635082398a4608e611c8555846e1ffa26cc4d91f09153626c8f868a8f3e4c2a3c4491f2914567ec85158a2a3f6a2a1c8510a87215c2a1c8590a872e042a1cb930a871584156453396de2b92298c5350a6314e4298c1430a5114be20d83c6893b001c24e45298a1214a628083248a4f215c448452590922e0a291c65f0a4719d418d42b5856a2e0228ec54505010f661a083d8898f2e4c263c5cd098f131c28ec509064909ae2ba826a8a2f1a8c28bc12d17050fae5c283eb8dba22221ecc43d07b10d865c283618dc20d865bc888886bf2e2c1afc35f06c32fcc1b043e187d60f861f083168a1f2144448450787d2141e1ef831689f72e1427dcb6509eb217c44844e796de2b92134cb8304d32e04134c7c104d106fe39e81bf837e2e02272c6dd111113764c684dd93320c6a26dc251051513667bf84d9800a3e0226bc60509ab1c243b344d38dd2134e411888888171ddc20544d185d60c8a267cb85099f05dc18c415982b2133e0be822282b7056c267c17f0445131e2e684c782f6174225ac2510519129e4ce84a594d62caa24fc993093f269c18d449b934a24fa24bcb531725124e3b58328892325b4122448f80ea2df2240cae9090330ec572424592e209164ba8245971602ee1d08472808b01a4022c24b008b02ec239401185ca004616f801185ce0046240801180220116515804483930554192404582ee01165c9804597020116556804596b60116576804595e2011660080458632011602281c98e3607260e48245856e0916122848f891e124624884938086124e3ae84938f52124e17084939716124e1d084938986124e2398493894226b2248c10b09230424248c0690923032c248c0c50923092c248cb7d09230e84248c39709230ea4248cb8b09232264248ca63092326ac242c62b11e5011618c8045972601165ad804597020116556804595e20116022848593ba121615b8485912a12163a981c8808b1c6c02242e192c60b864ab831a808b2e4c022cb81008b2ab4022cb5b008b2bb4022caf1008b072402242459726091657a824596a6091612282e1966e298a022c04505c3001c170ca6305c32804170c89905c30e845c54045980201165c9804596b6011623a8045808a0b865c582e192c60b864ab82e186360b8657a82e1936e2d4a022c007008b1334022c2e1008b2804022c8c100890b8652c82e194ce14d2022c007008b2804022c8a7008b22a4022cb7d008b01141ad404380860b863058b7c856f2554242424b88ea092e239824b81a6092e08b831683932e040e4c7b1039312943ff401189020046173801185be00461728011972600465ad801197020046556801185c200462498011802207260e4824b9812092e51a824b8922092e5c5824b95e6092e24b8b5483932e4c0e4cb8103932ab40e4c40703930724125c32904972e4c125cb5b04972e04125caad04972bcc125cb5504970b3c125cb37135507265c981c996b607265c081c9955a072657881c9980207261a181c98e7607260e4824b9002092e3d8824b84960ade53b82b794f60ade24282b7892a0ade5c582b792e20ade24d82b792c60ada24dc17709370c6424dc49509372e2c24dcb9309372bd424dcb530937093424dc245093726dc24dc47909372cc424dcb37093716bc24dc425093729ac24dc53d093712e424dc42b09371c7424dc76509371d8424dc8830937184c24dc6cb09370324084449589861252242cb93090b2d6c242c9610909092e5c0824b9726092e556824b8e76092e400824b8f62092e3fd824b96b6092e578824b9802092e5a7824b96aa092e125849b893e126e247849b845a126e4b0849b92c6126e5c5849b82ee126e18c849b8986126e267849b8942126e3d4849b8ebe126e028849b8212126e24d810a89430e84250c535094311cc250c5af09432cac5364011898a0046250801197260046253801195ea004625a8011865200465c08011898e00463d8801180220ada267cb93099f2d3c267c439099f0e8423a42b797260ade5ad82b797020ade55682b786360ade0e482b795e20ade15b84cf857e133e24f8b4e83932e4c0e4cb81039308e40e4c23303931fec0e4c2c5169d004625080119726004625a8011865200465c08011955a004600881c98e761fea008cb8100232e4c008c4a700232bd4008c4a1002312d4008c3290023131c008c7b300231ec4008c34300232be4008caf700232d6c008caad00231f8c008c0110393) (ReplayFast.packedGroup 6 0x13545be47d392da1f4e40a8aea8bbb01ec2eec07d0bbb01d42eecb7d0bbb226c2eec99d11e517662ee85d98bb22e5a3e7c04d0f9f013c46144fd80fa13f627e821a85b32e0c16cc0e905b30a7416cc64305b11f2e2a28ae48f87147457247bf81921efe33787bf82121efe01f8b7c8f731c643dcc7110f732df43dcc075034d1ece38c8b7c84672e4c119c2330f6708dc5a947ab8e521eae38783288e3b1c743d5c7190f57123c2c040bd8c1202f630980bd96fa02f605e810883fb1d7c0fec1fd0eb91e9651887a18f521d723cdcaad15d91e6657687998fca2e023cbc0c90f2f198c3cbc60b05011e565768793955a2e4a3c0c9ab0f011e46245879186521e4638487608f1b0b14194478981960c5a1cac39517011e1e0eb831a8f0b0b7c190478394621e0e51c85348f03297459b416182c21e060878781810a0c8a173c2df05cf0b9c3c0cb930f032e043c0caad16a51dfe10583288efb05dc23940bb82de02ea3bac6a10a491dce18483288edf2e4c3b6c595170516de23685b78b6e2d5a3b5c1c10a491d560b4874f817e042238bc51d0e2f023c14346e58d361b96350831a8bdb09642f6460b833e2df22f6c18f051117462f68b7c85db0bb42e8c86917010f0e5c083c386520f0e24583c38f8620021d8c71707631c4414043798b2617421bbc6e106ef1b9418c4375922e0dd6489859e86e318141b8c60b06e318241b8cb8b06e302fc1b8c16b06df0fc4084436384a20d8e12e836397020d8e4098363955a0d762458800866f0a0419bc289066f02d419bc64b01f719245c9402b80563462009c013005f0dc4017c337005f0da4017c37d005f0dac017c367005f0d94017c375005f0dbc017c32b005f31f4017cc77005f00bc07dcd7b01f735b407dc3bf01f703ec67b4337866e0d761b6835d805e0d766bd835d86f2346219bc02f066f35f419bc3cd066f35ec19bc3771aa100ae19b802b80560d761df8d1a866f0d8c19bc32b066f31f419bc36f066f0dd419bc365066f0d9c19bc36b066f0df419bc02b19f90cae195833786ba0cde1d78337987e0cde61e833787620cde627833797463142017c337005f00bc1e1c3c1078734ac1e1cd2907870f0c3a7cd4317a51d363a6874f97061d3e3a78755970a1d56751875585ce3a823a6c74d0eab2e4c3aacea30eab219c750474f9d461d3e1828ea08e9b3a8c3a6c2f31d411d167b08745867a3d8a3a0cf8b0e8326bc7c4473f9f621cfe0038fb28e6f3f0c39bc4cb1f811cce7e4873380123f2a396cffd0e5b3ffc396c72d0e5f2c045c1472d9ffe1cb62d08ffc8e573fcc395c46d1fe91c9612882868e470c94391c5290e4712cc29b423f95ce08fe11f88c68e2b209c31b470d8a521032329c5350ca7088c329c5390ca70514329c18f0ca51c2e0908316837b11b40decaad081106d60de81b5836a2e52382ced70e0b227476c470197021bf606e86fd81c62e522dec5bd0df91bfe388875c8dfb1e7c5c246fb97161bee18d86fb85c21bee57386fb847e2312234c71108d11be63ff8b808def18245be46ef97061bbe42886ee8deb18ac37ac89b11f109963d9826584ca2e02379c1910de7069429446f1a012402a377c7ad0a490c765c9831d8c220c76353831d970a0c76434831c8ddb26ac59742db85b62e0a354c7b70d531ec4354c6ed170106c605f86a8835b06c40d6c1ad17291bb65c186ed85f21bb613282da8dd70a04375c28b0dd7154c375c255062d1b9e0ca82228db713bc11146a78d4e2e4a36cc19f0db301d411246d780060c6a369c5390da7053429a46d19b4a1b4639e8da68d9f1ce45cb464f8c9e088a340c07d0d01132e26586cf946e2e2a35cc8f70d7330b447a46b388261ace20e83168d5b0fc4354c04d021117a62f48b7c8d4f2ab4346469588da1a32347c36f06e91a365aa8b928d170fbc239449b914a126a343c251036d1a1676b868591563b62340c07b0d0301d4340c8f90cff226c5be467b84a20a2a1edc3db08e90f9623b83e588e60f961f286488cd319a447b4213842614e2068c0b901a3034432446798cf219ee33d831a8ce713bc10f4669982223f232dc77b0cb707bc5c1463b96a22e4a182c3050c75196629c86598a6a19660bd8653829a0c92328c5451661193e5d5821e8c9b28e4326ca310a79192e42b864b90be192e5c1864b84a22e02324c4350c9310f418b46478eee191e3b5822282e322440b8c89502e305c41914645816a0a1a234c4c308d311a45c54643823e190e092831685af25b416bc46d15d502065c1808185ae020604082da8c830944144463d91a218f646d8b96860b0bec182c85917050bce1798305860a18f65c2863b90c22e022e3c8ad0b8f22cc2e3463992b218e64b2831a8c6f2e1431bc16f0631145e09585178a2e0c5a0dbc195051506ce0d981b7836e2e5231ac857111d18ce16c8b828c5b2df4316c5f30c5b30342f541c5838a0c922d0caf90b4316845c94625946218962368aec8c471b8423c462188da18862b08aec8c3f099c18d461d97021876158861d8f7218761328b828c3725cc2fd4619821618665d2810e85630ac45c0461785b22e0a30ac19f0c2b068c30acb7d0c2b18143ae4611972618465b28611955a184642f8b548bff1b2c2ffcc0f0d9117f610d85fd844a17f604885fd82ba0c922fdca2f15c917e6279821a8bef))) (q (q (ReplayFast.packedGroup 6 0x169630385a4909326e4424485b8c0a1e9242cc19505192156198849c836b2d941cd41ad835a06d60da83248f0b2e0c3c2c4310f0b1dbc3c24849936e0c6a421cb830817102c425444b823a0c5a222c4450897112c5ca484195522bb241fc3a1107f132429a476f90a21dbe42f876e906f077419248218b2220862cc881d9726207642b8b828f171e2c10d47858f5a212a399c0910e670c94399c4b30e67055429e468b87421a2a116c8f3045b23e4116c22d0e67091c18d472d8c921cb61f384788b7f23ec2dfc2d311e50e962df83a5874a2e2a2bcc99d0af3245c47941c7838e15e627082228ab73b7477643bb9dba3bca1a4c3bb0691156671e873287670ecc716436786ce376a1e8cdc11bb50f266e08de086fb36646d5436b86d60df21b3c3670793156c1e4c55907930f241e8424592da09121e4c36907910d963c28b8486570cac1b243bf86560efa015c32b005515d6195872c86cf0cac1b3455b8656156a2acc32b0ab10f4619583d087930cac1e4436986560da22b9c8711579146e5878b0c861f0c3c2bc4345861e0d1202ac51b00a90db62ba8572805700ac1b6472d805634ca1dfc3bf0e590d961b28d2e8e5b0d9469a436986ca0da21fec72d20090d667ef835887e70ff47eb43ed87e60fb219ccf2b06711fbe79587ee90233bf478947e99dfe3c52005c00b1dcd1d163f48ee687af1d141eb47d98e8a1f62404ce371c991cbe71b8e4e830337b40c0454d9bda1cba009c0131ba50f360098dd087830f041e6436d86da15321b2c3651a291ffe803900a875f313c1d747f998a20eba26ccc5109b10fb61f68f9e8fe30fb47cc436586ca33f2015c36500551cb67fd872c86b33f941ac43fd9f520ff21f9cf5907e50ce679f83388fdf3cf419c44019e7610021ffcf3707fd1fae79a83fe80173b1c00547e99d8a002a1a8cec306a11f8e7608350869f3afc1a747dd9d7a0d3a1a6ceb906990d2675a834887af3a441eb47d99d1e0f5a1e7ce8d079d1d3674583ce878b3a1c1e243bd9d060ef21ddce7f07751d1673488108e83398c40e473f9cbe208239bce5b10a91cce72b88588303380c0c0472f9c0a06021dcce0107711cae6ff83b8876f37f41db468f9bf60eda1dacdf9076915b66fb83b4876737cc1d943679b860d9e1b38da88ab736b41b3c3671b2d15661b38d9a87ab35e41ea43d39aee0f4a1e8c55907a10df66b983d086cf0d9c1be455986ce35d21e6cd53079915366a883cc879735341e543c98a9a0f221b5cd4907910d9e1b3836a8a9b352c1b3c3671a590da61b38d3080570da401543bf877e00aa1b3cd1306cf0d9c67d432b86561a3a201d00d08050ebe61e83ae89b330fc1d743598e560d661ac87d887fb1ccc1fec73707fb15641fecfaf0e7d0fce1f987e887db0fb43a043f387e615321f6c3ed09b10fce1f98f7c87db0fb47bd43f387e615b21f6c3ed0ab50fce7af87ea87db3d743a243d78ff21f721e7c7ff0fdd0f1640487f0877b210c42043bb90921d320c0c1810fc50ee61fe8836876f0fcc41f43b587da216a1d9c3d710b90df66b883ce86d7351c1e2436586ca0df21b3c36707790d961b2836a86cf0ecc1dd436586ca0d9a1d9c3b9076732d41d9c3b7076731ec1da43af87660ebe1d78c528b43168439748c78c1e231e30988c7819204220b8c17106410b6614a82d889ab013426a48b389da22ca38ec7110e391e5e33287968f7f19943df42e785ca0b9a05ec60f017918560ca8614918b18d45c2449b867a126a287c50f1709134e2698b848a5f0cf429745b795f216da448c89117090b7616e8b8283170cec0c545cd8b9a2e4a426c84d1705223e4478b84911b22345c2488b91162e12422c8451705211e4238b8291872d3c5c947fb8ff62e02425c84b1705200e4018b80900320045c047fd8ffa2e021cfc46d073d1c0e19d87028cab000c32a437b81b60dea460c8c71715173e2e78b9285ab0b545c145d58baa2e4a45fc8cd171518fe0038a008bd717ac5be43ab88da0eaa190c32117090c6618c8b84863f0c7c5c245f38be62df22f7c5ef16f90f1e19e83c6866b0cd431f48bd918a2e2a45dc8c917150c264618b8a858b0c2416248b9934222e637086ca881707d420547c184ae1f063e08b8084172e0c105c20b1173083442548b7833e086a45ac21f116b086c45ac1ed116b079445ac145064922ce20f85b0915f2e14457c6e1111d22b61cb85349153036c454c0b5021d228e06288a380820422218c5a1086310c45c14893945a224e510832891130364444c0e9062d220619e893e90f70b7c43dc2eb0eff2e0c3bfcaf717250b16162877e90cf1b14433c6cd10cf08b4433c2490f0d12b61a184ac870b2dc41c24865883e21861cb84728c3b1eb430e432b865631f242ece171c39216e70b8e1e90b339ac73748559cd639c2424ce931d2d210e7498e988e9b1d3475348418e9a3aa241fce171c4120de70b8e22904339ac739481d9cd639d2408ce6b1ced20267498e9a8fff3a4c74e47f99d263a7a3f8c74d1d551fbe3a68eac8e8b1d147b347eb8e8a3da23a0c7411f1d1fa63a08f908e7f1cfc7db47378e6e3f1a399c7331f9d1f8e70b8e248fbb1d34757472d8e5a4002017c02f1b411f667f78ff08e571cac7fb4013802636ea061c1010187030c08747d783d61f5e033822489ab010426ac05109ab) (ReplayFast.packedGroup 6 0x240e16889038652240e51a89038c9a240e3c189038916240e19d89038f7a240e5c589038a22240e1d189038a52240e40189039272240e0d0890381ce240e481821a8be32e042f8cb830be302fc2f8c3fb0be304242f8c0430be3298c2f8ca0b0be32cc42f8cadf0be32b342f8c2d10be3122c2f8c7610be317c4507c801141f068c507c7c10515282e5c08a0b9706282e5988a0b9416283e1688a0f958e283e2418a0f891628363de880094172cc4505caed14170b44505cab30f2128265c18a099726282657b8b30940f18241844a05882e28162168888940724e4501c10f140725bc2be4a018516280615c822293ff1d744ffc2a90ae5064e0c989fd84a60a12260c3fb098325a423a44b7898212da4fdc1ed043d27e60e8847089bf14dc26fc53909bf12bc26f49f7834227d60c7852893e707944f9c18f044926f64de876493e32e4c4f8c56113e3094c38649ef899614fa4e1c6c5138706a4364492d8da624b629c892d897226da47fc53511ff14dc47fc4eb11ff138447f48a78e3e229e453863e891b270c2464807900e24b63d6848c91b3063c46c426197060986130892c93db10ac5c149e98c5627a22f2c87b0bcb0b7c2f249eb9e9e27ae1d48f4c93d3254436249e7808a042a480c901070117ae10a85eb863617ae45285ea93cb07b416d49e19dd627865f78ee893bf2fdc23c49db816a276e14589db80fe043a491c6e50d8d1e36062878d833e0a02351c0430d471824351c9230211114669584518d4634a2134c2b904d11136228844d889a0c5a2f2c78d0bcb082c2f2c5e513b30b2c19449d1935e27464d08472939f33dc4e7c0eb19f127364d889c893973c644e5cbf51e2d272638c87608333066414048a1944a2286450863e896f12dc19249c7832a0a024d6c04d13590b0631d82c18582125a4e2c56505610d2e775834b86963ba24e1c8071701102e5c1840b8f6e102a4e0c48b170126fe4518b8a937b304c3b349bb90f62cc233ec67d06f51d8e3b189bb98421d720a6c14d136f05f419249b597a6052a4d9c67d063526c630489b1808626c65c589ad87f204224d1cafd13472bcc49d478d84161e324cbc71b132f1c1c194435f81b60c5a05bc0e5016f00a405bc317016f02dc1af470380961c0a3d9c0430f6701043d9c7b30eb9263e03d86c4931b2224087453b896214ea4c5c0c90d8d1a9638483288d3b1a9434e498995ee2cc2135c90b04d5261e49e86e68c8b09543224933972624ce5798932930b2bdc4c2caf3130b0d8c5c1448989122e024c1c075116d26061c38981801207124bfc3fb12ff25844bfc10f12ff0c6c4bfc00511111a7628b869d8d3a25fe1a0831a92fb2acc576497b95ca25ee6158aee913f227c44049798e2625e649183b092ef03b418b44df89be0c924bac3fb12eb0fc44bac95315cd0b165c082c597060b165c982c595ee0b1655682c58d4e0b1642582c5858a20024b9c5170c2d25662458959956620024a9ca3517150bb61768b9291df2df4477c89b11df23bc2da486f87f62b922b9c8130ae7122c49843ab90de0eae2b983aa92a319744a8c6710635174e06782b084232e4c108c5250423211c108c2110ba51176498845d8ebe11765be845d808611721e1cb9307872e041e1caad07872bac1e1caed07870adc1e1c9c90787287c1e1ca2b0787125c1e1caf3078508f6126823c84d7226c4794269813209a604a8269860e09a6134826b84d60c2a4a7c3f1036125360e8831a929701ec10d4949970a25260bb8318928f2bdc598494584ae2516128852492870b34194494197262506555894184662baa3e2c31b0f8b1b943e2c65d0d9912263e28488927f21ec598493d802224f615c81b692772e4c49dc2e51705142e285893b8a060c9249cc10f12732ec40894937818a24de0cf828a926b1a9449ac69d063524ce16786a68e0700ec5ca41ef83de1c0a498c7651263302c3af492f970624be12c892d83ca0b6a495ca4f1257296424541cd8ff607360e6880088472e0c211c28908470b6c211c18f0847068421149299bae24a60f78dd4924f2bf4493ca531665249651a8870924703145be46cf8e6a1b3a490cb85124305dc18c43a589960e961d28782923b215c48ec64b123b2e0c48ec2fb05651dee294877b870218423bbc77b0eef1ddc1944919932e24664528880922f198c36249159726245617985cc92270bcc5c9406980d2244e0808316922313245c549098dca1b32483c6e50bbd24162648905874211ea2a7c4ef0a9f0e8436941bb9b4e06ee0dd8da4865b153c196c32d0939240e0338b94893326cc24c41c5837e0712480c33b0b9523fe0a9832491d30e8447448fd946a23f6438878291ef03f415848f194562b920abc2b102af055c15a41ff840207fe0ff884a91df0824238423d839608f2476c20d0ff517465be85d18ba223b660885f291d72ab437c48e987522382473c67911cf2ad437c48e5843a2e5a471c09303911e2e03d878a91c32e2c470c60711bf226c18448db943a236a46ec2530515236e514832891b3094c14448d78ede0e6a46aca2911ab226431f48d3920a2e5a468c4af11a312e419248cf8ede2e0242ec07b10bb01d442e45a58b4a2df215dcae505770aec575485d8bd2226a2e9c3290ba7174c42e48cd9322232e5358b36919325c42fd487187422e2a42ecaa90d19)) (q (ReplayFast.packedGroup 6 0x17c427fc4f109ff260c27fcb7d09ff095c27fc4ff0c0f1314303c5350c0f0ea4303c8fd11c113fe43784ff89ee13fe18c84ff84ae13fe4c184ff96fa13fe2f884ff971613fe30384ff904613fe47e84ff94c613fe43d84ff8ca213fe05f84ff85da13fe27f893d8ec224f62f28a52926714e4499c5010ca5240e3bb822290df13c4437c25710df1c54437c4f710df23f457244f189ee13c612b84f189e221be2f8886f92e22e2a352c42110c117c626184fd874214d2278c3f709e3095c278c49109e31c54278c96d09e325c4278c42509e32e2c278c3a109e30b4c278c53509e311d4278c4cb09e31724278c4fd09e313c45c044fd972613f65568aec89e321ec59842ef84ae0bbe27b82ef91fa0bbe4c182ef96fa0bbe30282ef97020bbe52982ef94c61a92169c53905a72fcc29e42c5908e0b160eb884a84af29ac12bca5d04af21bc12bc4f104af0bbc12bc19504af086c12bc06704af01bc12bc07b04af088c12bc98304af2df412bc4fd04af0c8c12bc5f104af02fc12bc257058b26b4162c545058b1474162c4c5058b2e2c162c28d058b14d4162c89b058b2f94162c2b9058b0ea4162c8fb058b0b4c162c323058b0264162c2ed058b0b14481cb8312072e2c481c4f112072c74481ca631207212c481c64712071ddc481c8db12072bc4481c2c7117d1df619d8528858b0fec162c415058b0584162c109058b00e4162c425058b1df45ca42578646095e2788257832a095e11182578132095e10d825780ce095e037825785da095e05f8257963a095e531825794a6095e49e82579706095e12b82c597020b1617482c5858a240e425890385e2240e481893385761dda174c7c105d31eb414542579706095e1918257832a095e11182578132095e10d825780de095e1768257817e095e17482578576095e19482578eee095e425825784ae24ce3da828a85d30c8c174c2e912670fec499c4151267043c499c933140310943bec38f0ef9124e5c184938926212a437c86f14d5261e5768987985e2baa437c32310df0bbc437c0bf10df0654437ca5d10df2cc4437c4f710df1b9c437c98710df086c437c09910df2e0c437c06f10df019c437caf710df2e4c437c2f110df240c437c86f14031314500c535140314f4500c0a514032e54500c0391403044c500c02703b5240e05f890387f6240e08489038362240e01c89039716240e5ca89038886240e1c784c090df0c8c437c0bf10df0bbc437cb3110df13dc437c98710df2e0c437caf710df2e4c437c2f110df298c437c6e710df0264437c87b10df0bb4437c9030be3209418c44fd832a13f22ddc153056513fe0d184ff8f720a02196c6590b610c760d1828085df0c64177c2ef063b0c74196c825065b13c4196c8fd065b2994196c323065b16f4196c0bf065b0cb427fcb8109ff13fc2ddc7cb0b770ec42ddc7650b77295424544ff8b7a13fe1fd84ff88ba13fe52a848a865b16f4196c0bf065b0cb427fc3fb09ff1f2c27fc3b109ff1d9427fc2ed09ff29542f2432d821e0cb6084832d851e0cb6021832d94021d7218eca63063b0bbc18ec323063b0bb418ec4ff063b0c6418ec825063b02fc18ec31d065b1344196c2e5065b2e0c196c5f1065b28d4196c64d065b2e2c196c5bb065b1424196c501065b24e4196ca5306591c760c7828a865b28d4196cb8b065b132c196cb81065b122c196c483065b0cec196c7bd065b0c94196c803065b1544196c1a1065b03b4196c0db065b16c4196c32d0e3b105c18b45f1817e17c618c85f1904a17c617785f189fe17c64c185f196fa17c618e85f189a217c65c085f194a617c624585f18be21c763b0871d80861c764d8871d90de04222f8c71d0be3068c2f8c7090be314742f8c97d06510c76191831d85da0c7627f831d817e0c765c9831d8be20c7651a831d8c9a0c763c1831d97160c76050831d814a0c7649c831d87460c76042831d92660c765c0831d955a0c7618e8a09891628262418a098ff628264008a0981ce28263de8a09972a27365c189cd80ce27360f5821e9267038c499cb951267019c499c21f126700c4499ca05029517c619185f185da17c627f85f1930617c65be85f1817e17c650485f0863b0b3c18ec2d1063917c65c985f1970217c655685f1926617c657685f1891617c64d885f1939a17c628e85f1834617c2504c0bf1411282e4448a0294130c8c504c2ed1413294c504c5e514132824505c3fb14172b94505c9b114172734505c51d1417068c3b04a09821e28260848a09851e28260218a098ec2280638e8a0183460a2a177ca6b05df0c8c177c2ed05df29b4177c31905df2094177c0bf05df0bbc500c2df14030044500c2e514032804504c1a314132824505c32314170b7c505cb8114170b94505cb9314172ab4505c825141723f45784a09970228264998a0994da28261fd8a09821228260218a098be228262458a628be323f43b042ed85e60bb2177ca6d05df260c177cb7d05df0c8c177c31905df2094177c0bf05df2824177c4d105df0bbc2f8c2f10be317c4505ca0b141b26c4506ca63141b2e0c506cb81141b2cc4506c2d1141b122c506c6a5141b2b24506ca0d09051a9624586a595e21a963b086a595661a92505c8251417282c507c29f15c9282e5c18a0b904a240e5c0890394da240e05f89039662240e15d890395ca) (q (ReplayFast.packedGroup 6 0x2b564838ad58d922b564c98522854f0aa4153c2a70bd12b465248ad095a7168c569c5a116652b4629a8ad18b562b464ce8b2a959f2e14567c851111d11be5b6846e959328d4564c82515c92b0e2368ac288df0fc4237cb8b08df0fd4237c3f708df11bc564ca3515c911be2378ac9904a0c62562c5a116612b0e2d08ac3967a2b065c98ac185e6102255fcb85157f203455ec85f111d2aee7138abb84ba38a2063c109018f031c08947f197021fc612887f08947090c251c4a310052ae61fb8ab987ea2b924e9ca6b13a726445954585875216164e984728ab711b42adc58515d5100644d81ae87ff3c041ffc9e10ab50fb679183ed88020fb61ff83ec956f0e3c5ca4ab188862e521f3c3dd07cf1acc1f3c47307cf11dc1f3c43507cd2abe00a849c93d7144c5ca48ed918223b661688bc87db14541f6c9eb07db3d4c1f6476b97021dae556876b91da23aa0d4c1a90ed51fae20087eb87da1fae7a983ff8fd60ffe1ff8aaf93963c72553c5610b1d2a961d0847495472f7c3c74a9f88822a7a550c20d065123ae4758b80953f10e454fc849153f000c18b4a9d97062a7657b884a9537168416d45d381a6174a54cc4f30a69121644d8484952f17bc54bc21510012a56038831695230e84548c3f108e5090e40082438486200a0c1c3090307060c45f421184222a465b08b9295131b845444a8f91122a3e1f0810a951b0ea42394a8b8086042a544c9a10d89291e6958a479a52291e2288a478a2e2e0a1e9c3d3148d1fc644482b087e7375c1f9c7711ba90fb67aa83ed87da0fce3f883f2950f096c1454a858b9211d2516ca2d150b1064542c50714ed2a0e0218a838c122a0e5c58a8387e22a064f3810894fb255453ec961063528b62078a2d886a11da20cc3170833141c20cc41908e5248e12982b28ee72544491473982d228321f9cfa507e51cd65598af085830b0439ac7730c7518f639a863d8e7218f631e848a8a2b3f8c28ac51506b118fe516863e94f72e0453dc7ad100529e616f832290bb01d442ecb7d10bb1c6442e43dd87ba29de21e847494e7192423a4a7184aa29c632484c694df122c3b04a698a8a2caa196c4ef0659299e0648a678346299e3ea828094cb28d4532c97115c927564ea847294c310a42394a5b9706295e4288a5790ae295e5c08a578ac22e4a52ac51d14ab26ac59544e989d2295625c8534949f0324527c1a3149f1f54145408b9702022e129808b8516022e04582b2949b17e4526c21f149b02344964a4b85da0c8a524ca6d0a69266e24f86c8839302440e4456b8ad6266e4a8899b8f8a266e4cd86c49427154c29744ed89da22b24dcca35137324941ad491f8996247e2c48ae492372e1448dc8250809184e179861385d6223a303c91f0c0f246c2394575972615d65558575937215d657b849682bb08940aec15d0435153621a847887ab04241eac0430f4906060cf86068027004c0c0432b80261532028c05106550efe02883be86d301441b4402b80560f521f6ca1307d90df62ba837c87e7184c1f947f194261fc21b3c05106cf15d41b34a478aea3672522c5751b3d00be0178db894872974214415d82ba290e04a83248bcb0bb42f2c48b0bcb17945c0431d8e320c72520c8250f4910a62148a41884a2caa51fc7190f4924b64968534947b209c51ec25d147b094451ec64b147b2e0451ecaad147b19e437c4a3b819228ee337828094730bcc51ccb931473217c51cc85714732e0451cc47f1705207e5c0881f8ac6207e0aa82b2880f207c203cb81080f2ab42034a079716281e44d8a06946f086c51bc223146f00b451bc099172928a60218a29807e1d7a513c6e50d9528962368a25955a1032511c0850e0528862c98a21882e16c250dc7a9112928665c98a19955a230a0e4c17d0391285e2a28288942b14a416949118e22069a440c66f11031c643ed43cd85a60f361e6852890ab01ec42ac63104350dd6485837592220dd241bc509106f12cc29e4333866620de44e8b8a83c3078441b414f9726053e2e6814f8b9e053e0a788558b220c923e0cb850f8305a418c43cd897621521e0c89711010dce262853484bb09741b9c7c11705004e0178013879a004e6de801380260dce6d2837397b6369a015c051005700ac1b9cd4306e70dcc1e049cb9e5a272a509cf7514270fdc7bb46139fa6184e5368fd0805f00bc2bacd930aeb068c6ca405198f201460288575971615d63098c7680a331e4028c05118ed004e6db8012878315d41e04a118f3e0c62352c3f50d49276641489d983fa27663af89d993b22bb2507c6090bd11f4e55687d2941b095c61849ad84aa26b2504c37116f9280676b8a0186663b623fbc7f713e3260415949b784e626de2a489b784ee26de13789b78b4226de26d89b7851626de5c189b795ee27c24d6c0d90561260e4288894927b07f449ec043127b042449ec3fb11bb162c572486f821221be089886f818e21be03f83168e1b1c345c94607819a0a0227fc18f11b906be2f781af835e17a212bca5d04af095c53544f787ee1a9212bc257064513c621282448507025414142ef8da60bbe4db853884af095c177c4f705df260c177cb7d05df21bc177c5f105df13c4177c2ef09ff131427fc53509ff0ea427fc8fd11c10bbe27f82ef84ae0bbe18c82ef90460bbe27882ee89ff13dc27fc86f09ff) (ReplayFast.packedGroup 6 0x24ae5c1892b8022185a3f3caff0fcf29ec3f3c92b166d190e1fd8a3e8257190c095c12b0fcf244c3f3c81b0fcf09fc3f3c5510fcf1b743f3c6e10fcf0e843f3c3f10fcf11cc3f3ca3f0fcf228c3f3c5a90fcf2df43f3c8810fcf1eb43f3cb830fcf1b4c2134795943e25f2321c12b0c87244c321c5a30c87206c321c2770c87154c321c27f0c851d5e3cf86da8ea30e843a8c3f10ea3109423946438dba190e37086439272190e1d0864387e2190e23a86439146190e54a864396fa190e16a86438f5a220217dca3115d904ae489812b8b4604ae40d812b84ee04ae13e812b85f604ae09586438c861d461768751912a1d463cf86da8c870b6c321c85116f104ae17d812b922604ae2a2812b903604ae13e812b84fe04ae09586438136190e32187518f3e1d462c0875189de1d46191875180f61d4601687518f2a1d465c487518cca1d463a8875789e21d5e1228757935e2b623a8cae50ea32bac3a8c7570ea31d443f3c6970fcf1f9c3ed4b8987e2288a3cac0a50f2b14443cac7830f29190e40d8643912a190e17d86439226190e176832282570bec095c9130257168c095c81b025709dc095c553025709fc095cb8902572254095c2ed0257217c095c8510257185c095cb9302572e0c095c40d0257173c095c0cf02572a54095c6490257190c095c939025704ac5c6c6650bbd2e263d48b7e970f26bc5c3c42515b12dfe27782d285f7168c17dc81b05f709dc17dc55105f7223c17dcacf05f72e0c17dc2fb16fd244e4898b8797162e1e2d18b8784ee2e1e2a88b8790362e1e0bc8b87862a2e1e0bb8b7e952b048454ac0d315291d9657687658fda1d925bfcae316ff223c5bfcacf16ff217c5bfcb8316ff0b6c5bfc42716ff2da45bfc4ef16ff054c16949138a8a244e18a891382f2244e40d89138aa2244e51a891382ee244e5768913959e244e2368913955a2da218ac81b062b2d5418ac31512252dee3db87da947f042451fc8a3147f013451fc043147f28fc5be4b79911e0c8a5b8c50716e303b40874b6b95d62dae2368b6a964f10f423c40ed911203b659380ec944724e4511ca23021121a6556886996ca2baa17dc2fb10d30bcc434cb8110d321a45c94b6b97022dae44482b096d32e0c5b4cb9316d316545b3c92f0e192d863888a8296bb00fc08444a5935e129621284a482db05a40b64b5b8a8a2bb20d5c1ab16b71c441454b5980220c8a18ac31516b305e45acc81b16b32d945acc8c516b32d545accb8316b321a45acc2fb17012d5e3378b57807e2df24aec95712bb25745abc95b16af06c45c54b5582f22d5618a888e8b7707242dd4aa7901e2a9e55a8ae693670fdc4d9c16b08e509060758241848226ce4d98b8094ef2dd453bc99d165d23b64768b8a8eff15843bfc2510efd19b633683c091a70fd455348c18a2227aa287c80f0a1d18060b586018c02230635988c187be29da458c3e9078d180623b860188e618061f4864883132e2c0c4c773031322c40c4c95703132e2c0c4c89b031323040c4c8bf03130624300c60111a52d4e1fd810e8bf301f42fc4b518dba22525a7c04d02190db6294836d8e1a0db606785ce86171714185c08906170e7c185c30706170db418545938b262e4a225c0cf08950b7603d82dc969b21445c04b4b96ea101216ec9af05bb04f4362412785b6049e09382dc8c77178c31dc23b0c7510de21b8b82968f1ecc5c544939706124e14b849395fa124a18fc179063f21e418fc2ed063d1dd65c1877595fe1dd233fc4cb0cff131433fc4c30cff1d7433fcb8b0cff0fd4351443795ee10de42b8524886710dc219c43317290d7e026835f8cfe2e2a063c803018f1d84063c043018f031c1afc35f02251236559848c968721545a1c62b1687067c5be4b2d965a2e025a0cb411687032c5a1c0b5168722245a1c507021520762c9881d8b3620725a0c1091683044c5a0c0d90a0d19fe021867f807e19fe33f85e8965b1a0c37c43d590b60f52076c31701db2224076c0ed11d52ca601f87cf8cfe1f3a593c0db11d52a0e0208a8392a6291601f872780861d72017c02f1b9d1b8e0178dcc805700ac52241ab8e4e06ae0d58b7c82f31b8c0bcc179170925fe4aa897e847f255c11f47f788da1fda05bc0d7016d13a63028a8289bf13a426f491d90be2472113c897044d2c2e01f8b0a9373132c4dc4a3f903628fa351c60f0d451ece02687b2936318144d8491992c2246242dc82710b518fe38d863e8f17068c3c54b2596fa2c963318b24942b13bc50a4a0f8aca0c5a113c229044f089c507cb7d141f18ac507c951141d2c963028b2396fa2c8e31585e896432db45724b1b89962c6e518839886df05dc1b74b198b422cd258bca5d16550ffe78383ff9e120ffe1ff8f02962b0fd458ac3f709012c4e2088b1388362222588cb8516231ea4588cb6711212c3e42b8ac0961b2e14586c7a9161b2ddc4484b0b80862c2e0268b0b8b6a2e2a584ca5d161324342424b0385c22bc211bc23715d908d645d8235846a0c22403c80717012c065be8b018cde2bee30485b495f3173c57ccbe90ba92bbe2bd85d495d316741924ae395c62e1231fca630c7f226431f43ed9dea0fb677883ed9e160fb678383ed9e4e0fb2571c7a915c7205c2024ae18cde2b7631586c495b7065c5be4ad98dba2b6633286c495af2dbc2b84ad58dca))))) (q (q (q (ReplayFast.packedGroup 6 0x10340fcc1c90ead07de332890683570b6c0d5c617035707240d5ca950bad062e4b8818b9716062e4b6818b8742062e4b3818b87ee062e4ad818b89e2062e122818b8496062e4d7818b8dba062e332818b80e2062e513861681b72e0406dc81b01b70ac406dc31501b7184c063c69316a501de0318077800201de5c080778a8a01de40d807784fa01de13f80778aa201de2368077854a01de3108077930e01de2658077971601de06d807787f601de5a78077821a01de0208077808601de515807796fa01de4c080778e3201de3b380778eae01de0e48b7e80c70004031cb8100c7168c031c54500c7206c031c27700c709f4031c55300c709fc031c55100c701dc031cb8b00c7031c031cbe900c71884031c56900c70ad4031c4cb00c7036c031c3fb00c72224031c063031715540c5c8a3031725fc0c5cb7d03171c640c5c66103171f6c0c5c6a903171edc0c5c4271705018e5c0806397d2018e15a806381ba018e07180639036018e310806396fe018e40d8063800a018e1fd80638996018e28980638a52018e28880638b82018e095806392aa018e4b080638636018e031818b8d52062e36d818b8356062e29187da80c7079c031cb9500c7018c0c5c4ef0a6904ae1d0812b882211f206dc3f701b725b406dc3a101b713f406dc53701b716a41ce40c79702031e40d80c78566031e18a80c785e6031e30980c785d6031e18080c78736031e3ab80c796fe031e29480c78a22031e0f380c78dba031e1fd8a2280ef2e0403bc81b00ef261c03bc3f700ef25a403bc46d00ef0acc03bc2af00ef0c5403bc555111100062d180018a8a000640d800184ee00062a9800184fe00064898001825600065c58001930e00062368001955a00060008077943e01de564807792e201de1fb810e80031514000c12b00032e2c000c00100ef0fdc56440018a8a000640d8001825600065c58001930e00065328001955a0006236800184fe00064898001821e00062d1800184ee00062a98001800201de03b80c79256102203bc27f00ef154c03bc5a300ef244c03bc5fb00ef043c03bc10900ef000403bcb8300ef2ab403bcb9300ef11b403bc01b00ef206c03bc27700ef021403bc2e500ef0bf403bc89100ef22bc03bc077018f2a54063c5c9018f0b54063c0c701b711cc06dc06101b707ac55840c78b52031e22a853880ef2e4c03bc27d00ef154403bc5d500ef11e403bc50900ef16a403bc79f085500062a28001955a00065c98001956a0006236800184fe00064898001821e00060848001803600060958001971600062d180019036000613b800184fa00062a980018aa200063d68001800201de2048077944a01de3868077810e01de21a80778c9201de22180778a2601de444807780ee031e06d80c794f6031e39e80c78316031e40d80c79592031e44080c792c6031e5be80c78dca031e01e80c7972a031e0fc80c783ee2132000c7ad00031514000caad00032e4c000cab500032acc000c27f0003244c000c10f00030424000c01b000304ac000cb8b0003206c000c27d0003154c000c08500030a8c000c7e7000328d4000cae50003258c000c96900031554000c86500031b7c000c6d500031b94000c58500032df4000c463000300f4000c2c300032134000c61b00031ddc000c77900031dc4000c71b00032354000c0c7000329b4000c6cf0003000451b461b9036186e3ab861b96c21b6a161c2c30c370b9430dc7571121161633785858c36161631585858fb6161639085858b0a1bd627786f58a4a1bd642786f597c2088a2c2c2d10b0b0c442c2c6b90b0b1bd42c2c9af0b091f9e2a287e790361f9e09587e797161f9e13e87e7911e1f9e44a87e795921f9e55687e797261f9e17287e78f5a1f9e55a87e795661f9e4b187e78dca1f9e42687e78eae1f9e31f87768c3719bc30dc7ab0fb517ee09585fb971617ee48985fb8b4617ee2a285fb903617ee13b85fb8aa617ee13f85fb919217ee51785fb8c3617ee2fd87e7821e1f9e57687e782121f9e4b187e792ae1f9e23687e795661f9e55687e797261f9e3f387ed8fda28e65be8a398cde28e650f8a39911e28e65bc8a3985ca28e65c18a398f5a28e63728a398fb628e62928a39909a28e618987aa943f2e4c50fc851143f0bcc50fcac112572a5430b47ed8f521fb644a87ed8fda28a23f3c27f0fcf154c3f3c9130fcf15143f3c81b0fcf04ac3f3cb8b0fcf186c3f3c8c90fcf043c3f3ca2f0fcf2bb43f3caad0fcf11b43f3c1090fcf168c3f3c2770fcf09f43f3c7e7125726bc495c4251257287c495cac112572a544954a1f9036287e5178a1f95da287e5568a1f9726287e4648a1f8bf6287e4ab8a1f92c6287e30d8a1f943e28e63728a39970628e634e8a398c2e28e61728b0c943f010c50fc81b143f287c51cc7a51473293c51cc71114731b1c51cc07b0b01287e2318a1f96ae287e5be897d8c561b1a3f3c27f0fcf154c3f3c9130fcf15143f3c81b0fcf04ac3f3cb8b0fcf186c3f3c8c90fcf043c3f3c5fb0fcf25a43f3ca2f0fcf2bb43f3caad0fcf2e4c3f3c5550fcf22243f3c1090fcf010c3f3c9630fcf168c3f3c2770fcf181c3f3cb270fcf11e43f3c3170fcf2a543f3c0030fcf036c3f3c7e70df524ae439892a8fcf206c3f3c7a90fcf1f9c495c851125728e430b47e7932a1f9e58687e78fce) (ReplayFast.packedGroup 6 0x4e01780138656004e0dd80139706004e00986e387e637ba0ddc02f037724a4195402f805600be01781bb9b6606ee38281bb970206ee37181bb837636f2382c02b0e0b00bc382c6d11b651a16382868597161a12195cde7065518d631a8b848ef3086c3bcc21f0ef30234177402b80561dc66b7877182f235b2342c6850ee328045be472986821b92390c9691641085e10b8b968e3b10940a545158a2a0ff237acafd165d0c0e188830386061a32367c4f30d9f0e5c52646a996fa1aa638c8b008d3b2e0c34ec7ad0d3b1b94292465b912629ba31ccefb0c733c3c31ccf110c733c0431cc9e11de9050631c814182820c6a32ac55f0811190e57f864395ea24ea312c18f0c4b0684312c3250c4b14a4312c4af0a79186e0bf82208bf71ca445045c991320ca22d4cf4f0b530ea47a6459b85da166e43d84968b0b0c642c2c3230b0b1e7c2c2c2ed112912de2368ae689231e7c4c1448d923e2922221c28d0887000414543fb8c92173a1eac2590e3907e644481f9952a07e21cec7a9073b202c44a4395901e21a21b2c04d06cb010c47640638d8a018e03185de86432cac190c2d116610c5638c83158cc22dea189cb31062730c4599430182d6253a17ac4b705eb150424e42c3904a0f520ccc0c503310a96280853c85472dd4595429d8f462252034c10900d301a4085427f849e23ea104cb8104130a5c24641f7970a07de1b281f7864207de5c081f785ca07de0fb8b9283f3166c30b400183f20006000831883f300040fcc177170907de5b187d2839f25a45c541ab80f606ae318858083172e0c0c5c69d05a9050624f83c0825b010c096c03f025b2d5c096cb7d025b1c842da41259702049615a812597d20aba08dc3f7023705ac23c407180e2185a08acb93022b050408ac5910e19036e189884c80032dbc000407787e2228a031c9a70dc900062a2800190360006000806395ca018e48f8063924a018e518859e8003036c000c063000309fc000c00100ef25a403bc9dd00ef2e2c03bc64300ef05dc571400181b600062a2800187f600060318001800201de5c080778b4601de40d807784ee01de13e80778aa601de13f80778aa201de3d480778c4a01de518807781fa01de5768077821e01de0848077911201de02180778aaa01de5c9807780ee045651881158f5204565c08115903604561598115839e04563d281158ebe045638d87f681fb05e407ec1770809036e00080db9702036e2a980db81b603f644480fd81fa0456208849081b7151406dc81b01b7018c06dc00101b709dc06dc0db022b189415840db8a8a036e40d80db80c6036e46480db9716036e4b680db8742036e1fb80db84fa036e18a80db88e6036e2d480db970e2152031c06301b7000406dc54501b7206c06dc27701b709fc06dc0db022b0ac408ac46d022b2bb408ac4ef11f9036e1fd80db862a036e08780db822a036e4b880db9716036e02080db8922036e5be80db8c562e1a031c06301b72e4c06dc00101b72e0406dc5a301b7151406dc81b01b709dc06dc27d01b7154c06dc27f01b7036c08dc31502370a7408dc2a10237247408dc11b024b049403bc88900ef104403bc00500ef0c5403bc3fb00ef042403bc0eb00ef038c03bc0d900ef021403bc81b00ef092c03bc12b00ef018403bc38f00ef2e2c03bc47900ef261c03bc96300ef255c03bc2e100ef2a5403bcaa900ef148c03bc12d00ef1edc03bc6e500ef195403bc7db00ef082403b412d970604b616a812d85ea04b60f58b94824b0fec092cb81024b0a8c092cb83024b0e54457411b84fa046e248811b8b52046e5c3885481b7018c06dcb9301b7000406dc5a301b7151406dc81b01b709dc06dc55301b709fc06dc0db023711b408dc98702372e2c08dcb810237222408dc11b024b25b4092c0fd0255046e5c0811b824a046e444811b87f6046e40d811b8256046e151811a82571044548412597020496444812587f6049640d812582f204960d5811b800a046e5c1811b8c2e046e54a811b825a046e092811b8256046e4aa81f681b709dc06dc00101b70acc06dc02701b7018c06dcb9301b72e0406dc5a301b7151406dc27d01b7154c06dc27f01b7036c08dcb8302370b6c08dc6170237025c08dca95023700c408dc08302370fec08dc88902370b6408dc005023704b408dc11b0317062c0fcc47903f325540fbc5231171062e1fd818b82f2062e0c581f792aa07de29185de831711f40c5c175156d036e5c080db81b6062e47b818a81b7206c06dc0db03ef05e40d5c1771189036e44480db800a036e07580db81b2036e1fd80db9036036e08480db8546036e12580db8742036e5c580db930e036e4b180db92ae036e17080db9552036e37280db8a46036e3db80db8caa036e3ed80db841201de42b8077903601de44080778e3601de5be8077865201de30d80778cb601de582884e80c70004031cb8100c7168c031c81b00c709dc031c27d00c7154c031c27f00c71544031c06300ef01dc06dc0db03570a740d5c1ab03ef07dc0fcc3fb03f322240fcc1f9054b1554151c969054725fc151cb8b05471edc151c8a305472df4151c719054719843ed41f9903607e60bc81f9886a07e60bb81f9961e223a0fbc29d03ef06ac0fbc81b03ef256c0fbc96703ef062c0fbc17903ef07dc0fcc17303f305bc0fcc8c503f3)) (q (ReplayFast.packedGroup 6 0x2e6c50fc6e3143f1f9c50fc4ff143f068450fc705143f2e2c50fc939143f2e7450fcbf3143f12c450fca1f173f23545cfc325173f142c5cfc067173f01bc5cfc5050df92e761d08ad097372e0c5cdcb8d0dc52e665c18b9997262e6617c8b66971f2e4c5c7c529171f15f45c7cb8f17330b4c5ccc5a1173313845ccc40d173315a41924b8f8afa29de53b8b8f94da0b4a5c6c96d171b308c5c6c91f171b1c145c6cad1171b0e845c54b5d80fa2d762798778943f14dc50fc213143f12c446a49f1896214da45cc4270449228656982da8e570684395c54905011a3e5c0868f8afe1a3e45389f08a8305ac2a0c9a10a8320942a0cb2b0a83095c1b043b991720ee2017c02f0d1d13e645c868e805700ac6e544bf805637221a8c351097d0d3e1a784f887730ee42a0468f8e5615021dbc3b71141167634788a083f307e45c144dd8b3a2e0a0e7c81b039d0df661984dc85eb037c1be413382660bd21b6c36d172502de00d80b687cb0f945c249bf971a2e124d9c96d137d143e2878b8492cb287c5c24469903211a23fcc8290ff10c2e067830a8b370bac2cd466d92ca19b22ddc1290b7508261488208892725a44d942938526124a537cb5d170919ae3358b8e94b329bc5c245fb94b217ea57ccaf917252d561828b54923319dc48c4b1793c22e4a48ec5071319222e4d58b1687872e4c1e1cb810787217c1e1c82507870f0c445cb9911150dae4b0836a85b30c1416cc91d05b30b641584b99955a2e664128b99872a2e665768b99856e2e663a581cc87cb21441cd434b97160d2e781834b86960f925c8caf30c21178657a8b908ba31c242e8c5e10ba1135e39884d6972f14141924b9193222cd25c7c96709352e3636e888e919321ec59946399e1e18e631c8f02876b0ed446449cb84ba272e32588ea938b068c4e2c1950ec11136164844c91eb067c47ac0cd05011f8e3f184be86072e4c181caad0607217c181c2cf06070c0c47a435d9e0e0d724ccc85f11291a9e5c986a790c61a9a4afc0e9138906360c6895f84b20a2a3f7c95f13310ce63f783398672272e4e58f2489eb29f457542d185a22e120dcc85f037306e45c042d1901613d20dcc563037306e448e42cf859e0b461688610971330a444649999332227a4dfc3f7137f25a44df42c190960b0610582c0970f29ec5c3ca6d129d208e5c2882390461fe25bdc19508d50d26028834896c7294c5b1ca6306512d764468b5d9846223a5a9cb8516a71e7c1cd4b4b8f3e05b2420c3291083120c4204b21946a2c864b48af09603068425a4ae38eb62bb255dc1a1157715441404a2b970a28ae4128a2b8f520ffa2cec4270b3b167419248a79456229e53188a68b3b167416d4685833e1a1255bc19d156f07043fe4ab183422a660c788d490d70944435c2f910d71e94435c20305b50eae1d5886a89bb255426eca7d09bb137454ccaff166129ee0cf8684935b26b45c04a6f873629be60e888c87a7271c1e9c9a114d10f2e1e583d2949b22fc526cc0d117928fe5368b2a8fe71fcc44749e1901e278251cc25d1473192c54e444d9726113612d844d857211362268408945f237c5be4a1f901e2b3a46fc04d11bf010c46fca3111bf237c5c54a01970a280640d840493cb2e144f2c81b073521b62cc89e48a3705e428dc169111d0eb643583ad875a146e28d886c900b2e14402c85f100b201444749e1955a261a185c0a10617054c18548cb933a232a0e7c4cb039f13240e7c1cf09cd1dc629e877194da253a1b5c4dd06d7149c18d434986d60d2208ac12f0229156612a81248a9b104c2a6437d82d60df6223837d81aa0df6359847886930d241bec37d0ab31dc42ac445188a201423e7cb5d0f9f1f3c084498386d60df24bfc17912ff1ba418c47f992fe2e1232acb930cab165432a452795ea2cc226cc98317090ffe5c283ff96be149a007c16b0ea100365be800d89b200363fc800d801a003e0078b9487770eec1ffcf0d07ff0ffc1aecf2706b9239e5c088e791ce0c6a1aec33906b9001e0038324919b2bfc46645158a2a1bc2456c4f311591f763ee84f893ab0e5c54c496b92d6275648589e293071ba45a5497f8f3e25fa4c0c447156125fe5c2897f96de25fe36e8404929f2674151456d8ada232249dc2c7117524ae5af892b95ee0c4a462c70d118b1574192434d869a2312489cbeb0ba911a63cf846891ef144447bc38f0a6d235e21388d791aa235e0c8822491ab109c46ac32511ab138410f480989c2202627583248ee30f441d944a38916128a342c07504350ffe34283fe87a71dc41e9436b8ee20daa005c68500150eee34283ba86cf1dc41b347458d0a1d121d9cabb0765004e009880995762022397cabb0e5f004c39748c9957638c2462c6851dc100be0178de6805700ac6da48b9805e37a2450cabb1c65150655d8e3489f31a1477144bf8d0a3b921f2cf0b07cb3bc41f2cf2707c90cc62a08331897e0cc619884f989f222860d2849c90d3295c434c4271705213e46b8b848f1302d43c4484d832a10aa3f6c4c50a791fae2b082b2818f05e406347e784a21e9605f828a8e0b25a456446e384a20dfa2d4c3e10219135e41184d687cb3c1c1aec5a906b90f6e1d483db935e27521aecf230fd5047e5c1811f84b6047e5c1811f823e185a195c32b06bb1acc1f2432b887a0f6a0ddc35d1701) (ReplayFast.packedGroup 6 0x26820b9c173064f0c9c1c2c80b070b0e141e9c73907a72b3c370438593422caa193cb85064f05a418c42a389e60a8e19382a383420a8e25d849c82e705cc151ca5d054705cc1c241ad82d20c8a0b9c0bf02e705cc0d6cb83035b06b4151c687170107de0b484da835b2e0c0d6c173035b0f4c0d6c1f7035b06340d6c921035b129c0d6c195035b1a1c0d6c7d7035b0a8c0d6c3f7035b10540d6c169035b25a40d6c15f035b059c0d6cb8b035b13240d6cb4f035b01340d6c1c7035b076c0d6c3c3035b009c0d6c1ad089313ac224c535089314f4224c0a513d506b639181ad871a06b2151c1b705470654151c9c70547203c151c18d0547247c151c39505472bac151c46d05470a8c224c4eb089314d4224c6e708930ae4224c2c90893118420442a397260a8e0e382a38e460a8e23082a285af17745c541f7933a07de40a81f792fe07de0c681f783ee0b5e4e382d7836e0b5e3e982d785ae11265c984498a8211265c5844992d61126224844d85461136275844d8aae113622686e685472e4c151c5290547244c26341f7902a07de0fb82a3854612563cf84d8854707dc151c16f0547095c15143d382e60f4e5c183d387a612565c28495831a12562628495938e12563708495892a25be5c9896f90be29ba269cb8509a705e4269cb8902d90f4e39c83d2892b152424ac5290ee10b461688b8482e705cc490448789762e2a168c79f09a505ce168817382e6121e05f848792d2121e5c5848786e2121e40584879706121e566848795be121e261848787aa121e3a584879406121e42f8487892a121e28d848792d2121e5c5848790be121e4b6848792de121e40584878212121e45184878086121e5be8487914e121e2438b198a7a2c663bd8b19930a2c665798b198516287e24589c4890f29b4243c4e1090f121c50fc325143f2bcc50fc3430f21125650f849494072e4c501c96914072e2c501c0bf1407287c24a417386e205ce0b98a039016280e5568a0395e2280e4d08a0391fa280e5368b2a82e70b440b9cb8302e72e4c0b9c173140702fc501c79f14070f54501c5411407280c58cc57d163329b458ccb7d1633067c52a4a77970629de3a58a77851629de1648a7785722d9a50fc3d5143f14a43a5c1a10e9715241404173972605ce5c181738dc205ce1b88173901605ce48d817382e6176a26dc2e506450a0e29a828392660a0e25d828385de0a0e0c7828285a30dc4168c2d109b7202c26dc70509b72e2c26dc4db0e9726843a5cb2b0e9727743a5ca6d0e972b943a5c3a10f05136e56784db82d2136e50684db93422caa168c4db05a30dc4168c2d10e97287c3a5c85f0e972ab43a5c80b0e970e543a5caed0e9725543a5c74b14ef07341b54a1f943e29de4b48a77971629de4d08a77972629de1688a778f3e29de5c18a77965629de5368a7785a629de4358a77897613f250fc9a1143f0dc450fc80b13e1280e3cf8a0394f6280e5be857c93e32cac4f8cae513e329b447e454193e21506270854189d615061d0854093e30b4c4f8c86b13e312ec4f8c3a10a6921ae284886b93ea10aa168c9a105a30b44435c73916550b4643582d193ba0b422bcc8ab0af10b4616889f189d627c61b889f1901627c647e8ae485a30dc4168c2d113e30dc44f8c80b13e30e6c4f8c86b13e327744f8c30513e326844f8c37113e3202c4f8cb3113e32bac4f8c5a113e311b45b3486b86e221ae405886b923621ae0b4886b864621ae18288948e5713842a0c5290a8327c419244db89b615061b8854190a2150640585418a821cae05f872b8a361cae4d0872b94061cae57b8b308a830dc42a0c8510a83202c2a0c3e50a8322542a0c1790a8305c42a0ca0d0a8321ec59944db933a136e1b884db8e0a136e5c584db89b615065c985418a821cae4ce872b94da2caa2a0c80b0a832ab42a0c8fd15d9136e5c184db8fce136e0d084db817e136e27f84db8a52136e16984db94da136e58c886a86e315041b8c79f06e3287c1b8c37109b72e1c26dcb7d09b724ac26dcb8109b702fc26dc4ff09b71cac26dcb9309b714a426dc4db14ef25a453bcb8b14ef130c3b846e39216281a26dcb9309b714a426dc57d09b7130c3b843718a820dc650f837197020dc605f837197060dc626d83718dc60dc6370837194ee0dc61288371926e0dc65be83718e560dc6611837195be0dc61b88b8d938a2e363478b8d85be2e361828a6e86e32e0c1b8cb8106e309441b8c93706e30dc45be4a77933a29de5c18a7784a229de49b8a7796fa29de2be8a77970629de3718a778be229de5368a68943f02fc50fc541143f2e0450fc16b143f268450fca1f14ef280c53bcaf716611436285850d972a14362868b9694071e7c501cb8d140713fc501cb8714072df4501cb9314072e6c501c28114070dfc501c1a114072e4c501c5291407280c53bc28f14ef0a6453bcb8f14ef1c3453bc96914ef168453bca7717152e6e27f8b9b93422e6e3828b9b96562e6e5c58b9b94da2e6e49c8b9b85a62e6e2988b9b81ba2e6e0718b9b8a222e6e2898b9b8a522e6e1d18b9b972a2e6e0d08b9b80ce086a5c6c79f171b2e1c5c6cb7d171b26845c6cc23171b1ba45c6c96d171b2e345cdc281173706845cdc18f17372e6c5cecaf716612e6e5c98b9b8c262e3a50fc16b143f150450fc79f143f2e0450fcb83143f))) (q (q (ReplayFast.packedGroup 6 0x6360c681cd87ee07364b481cd8eaa073608781cd82c207365c581cd8076073602581cd96fe073605081cd839a081e5c98207840e09a615b826989b209a638182698a1a09a61c682698a0609a60c782698ca609a6145826993b609a2103c0bf040f105c103c42d040f2814103cb81040f2ab4103c0ed040f0974103cb5b050d073627781cd942a073628881cd831e28da0c6c173031b05ec0c6c0bf031b00240c6cabb031b13bc0c6c7c1031b1ea40c6c875031b28340c6c1ad031b07dc0c6c7cb031b1f0c0c6c287031b063c0c6c25d031b10940c6c5b1031b10c40c6c2bd031b19640c6c525031b0ea40c6c3a1031b0b5c4da400982f600260fb8009817e00260c6800982e600260e68009970200261bf800987ee00264b48009936600263aa800988ba00265c5800996fa002602180098076002602580098e7a00263ae80098346002638980098e3e00262c080098db6002614080098a3a002614580098ae600260338009840e00262a88009812a0026191800980120d1e0b0834795da0d1e51b8347864a0d1e286834788da0d1e1a38395896212b21bfc1cd06ff2e041bfc17b06ff07dc1bfc0bf06ff06341bfc17306ff1f2c1bfc7c306ff0a1c1bfc1a306ff1d741bfc04306ff1d541bfc11306ff01fc1bfc37f072b02fc1cac4ef072b06041cac5b1072b2df41cac609072b26c41cacb8b072b0e2c1cac59307c10dfe05f837f882e0dfe2168394839b05ec0e6c1f7039b02fc0e6c18d039b07341bfc3f706ff1d541bfc10f06ff010c1bfc75d06ff068c1bfc7a506ff0a3c19141cd82f607360fb81cd817e07360c681cd82e607363e581cd8f8607361bf81cd834607363ae81cd8086073608981cd851e0c8a0bdc1f702f702fc0bdc17302f72e140bdc3ff02f71e7c0bdc7a902f713bc0bdc68502f72df40bdc47b02f705ec0e6c3f7039b25a40e6cb8b039b2dfc0e6c2b7039b13640e6cb81039b14540e6cb83039b15040e6c5b1039b16540e6c1cd1725150627785418a8a15062a8854195da150643587928a2b05cc28ac0bf0a2b2e1428ac3ff0a2b1e7c28ac17b0a2b0fdc28ac9690a2b2e2c28ac7a90a2b2dfc28ac47b0a2b0adc28ac4d90a2b2e0428ac9dd12c9136627f84d9821213661c184d99576136649c84d98096136606e850c856f019c15bc14b056f00c4339417b88f605ee5c2817b87fe05ee3cf817b82e605ee277817b8d0a05ee5be817b8f5205ee0fb817b817e05ee3e5817b8afa05ee2d8817b96fe05ee218817b914e05ee0bd82b797020ade15b84d987420a0a15bc0bf056f2e4c15bc611056f0e2c15bc74b120105ee5bf817b82f60ade27f82b795760ade2a78324839b2e040e6c85f039b2ab40e6c8a7039b0adc0e6c1cd09b31cc426cc48b09b3172c5c844d3970a134e370888e892b0fdc24acb81092b1e5424acb37092b2bf424acaff092b0ca424ac791092b29f424ac7bd092b010c24ac003092b200c24ac977022111ee2128172882b034c20ac10115810ffe0fb8360872b1f2c1cac7c3072b0a1c1cac86f072b068c39341f7904a1f020c6c18d03ef2e140fbc169063106360ca818d88d606360fb818c85271014149c89505270bb40d6418d82e606360c68293904e0a4e4b682938f960a4e48f8293924a11ea0fbc19503ef06340fbc96d03ef05cc0fbc82703ef02fc0fbca310f8506360ca818d83ee06360b4818d970a06360b9818d817e0636149818d970606360c683958a3a0e5623583958cf60e562a8839597020e56407839589a60e565aa83958a360e5642f83958ede0e56386839588da2b8a0fbc31903ef02fc0fbc41503ef0a4c0fbc17303ef0ffc0fbc19503ef2e0c0fbc0bf03ef14740fbc67b03ef2e040fbc39503ef2e4c0fb43ff832a0ffe05f83ff882a0ffe0b983ff85260ffe5c183ff831a0ffe28e83ff88d60ffe33d83ff8aa20ffe5c083ff901e0ffe1ca83ff95d60ffe5c983ff88da0ffe2ca83ff8e1a0ffe18283ff911e1b82149c29307ff2e141ffc16906310dd63828b8a852b00fc5174293817e0a4e149829587ee0a5620a829592d20a560bc829582d20a565c58295969e0a560ca8295817e0a564b2829597020a56026829585160a5614a83758992076a149c3ff05271254149cb8105270654149c8510527203c149c375052702fc149c17305271474149c46b05270ba4149c53305271544149c5ab0527247c149c39505272e4c149ca31052714f4149c1f7052714a4149c29309b30cec241449587fe12560b48495941a1256191849590f6125659b89a086eb05a41baca0d06eb02fc1bac17306eb06541bacb7b06eb06b41bacabb06eb14741bac9a106eb0a2c1bac5ab06eb2cdc1bac22306eb086c1bacaf706eb21ec1bac375092b025424acb93092b2e0424ac5dd092b25ec24acb8b092b28c450a43ff87fe125605f849582e612560ca84958a3a12564128495880a12563ad853287ff02fc1ffc17307ff06541ffc51d07ff0ffc24ac87d092b1d6c29943ff82e60ffe5bd83ff8b460ffe05f83ff832a0ffe14583ff8a3a0ffe55d83ff870a0ffe5c083ff84a60ffe41283ff87360ffe57583ff87fe1256182849588da1c320acc15b02b30564206444d9702113606c855888931e7c48d43d38f52246a1c2c80f07c90dc64068ace864f14545c9417382e60c9e490832786e20c9e52e83279656) (ReplayFast.packedGroup 6 0x4de31b813796de04de1228137827604de09b832b86560b565c182d587aa0b5621582d5884e0b5632c82d584de0b52195c009065724ac195c31306572e4c195caff06571b5c19542bd80120af607782bd8c6e0af65b782bd817e0af60b582bd8f520af647e82bd904a0af63cf82bd95ca0af657682bd86da0af634282bd87ee0af65be82bd914e0af608782bd82120af602182bd80360af615e834797060d1e1ea8347868e0e2e5c5838b87420e2e27e838b85a60e2e025838b88ea0e2e369838b82860e2e043838b91aa0e2e033850c868f2df41a3c89b068f2df41a3cae5068f0fdc1a3c637068f0d1c1c5c16b07170c4c1c5c38b071b2e041c6c795071b1e441c6ca53071b0c841c6c311071b1b0c1c6c3db11f10e2e2d0838b97060e2e576838b88da0e2e0b5838b8c6e0e2e53c838b8fce0e2e128838b83460e2e0a4838b938a0e2e3fb838b97320e2e182838b95e60e2e420838b94de0e2e107838b8d7617ba15ec009057b18dc15ec79f057b1a1415ecb7d057b229c15ec3f7057b1ea415ec16b057b2dbc15ec92b057b249c15ec313057b2e4c15ecaff057b0af41c5cb8b07170e841c5c2d307170cac1c5c9f713b50af600482bd87ee0af60b582bd817e0af608482bd80860af631b82bd8f3e0af634282bd96fa0af647e82bd85c20af644d82bd80060af630082bd87520af61d082bd91760af616382bd86520af638482bd835e2d0a15bc3f715c9001e003877681df03bc15bcb6f0c6d03be31b80ef82d603be07782b7904e0ade15b82bd90460af636e8584856f02fc15bc0ef056f209c15bca65056f2e2c15bc3a1056f0adc15ec6150f050ade15e82b785160ade15b838b96fa1a1215bc827056f299415bcb8b056f0e8415bc605056f19ac15bc8a7056f0e3415bc245056f26bc15bc38b056f2e0c15bc2b7072b09441caca53072b2e041cac9d9072b135c241438b87160e565068b2a871b209c1c6ca65071b2e2c1c6c3a1071b2b943c1438b80120e2e495838b87ca0e2e5c9838b97020e2e12a832a856f002415b42bd904e0af653282bd97160af61d082bd89920af629a82bd91fa0af652e82bd95ca0af612282bd935e2caa15bc25b056f0adc15e40ef81de0e2e5b7894881df2484077c0ef0ae10dfe5be837f8e261002077c88b01df2094077c00901df05ac077c0bf01df0db4077c0ef06ff2e4c1bfc92b06ff2e0c1bfc0f106ff2e2c1bfc93906ff01dc1bfca9106ff0e841bfc3f106ff2df41bfc9af06ff104c1bfc41d06ff229c1bfc4e906ff092c1bfc88906ff276c1bfc8a906ff2e041bfc1a306ff1e541bfc85f06ff1d9c1bfc76b06ff122c1bfcb6306ff2bcc59a40f1904a03c60b580f1946a03c64f080f1962a03c65c080f1817a03c63f380f183461d72077c88b01df0db4077c00901df05ac077c0bf01df03bc078cb8b01e324e4078c07701e32a44078c3a101e30fc4078cb7d01e3104c078c41d01e31804078c4e901e32224078c9db01e32e04078c1a301e327dc078c9ef0ec503be44580ef86da03be41280ef801203be0b580ef817e03be51a80ef959203be4c380ef927a03be1fb80ef88da03be08780ef821203be05e80ef8a9a03be22e80ef85ea03be00d80ef8eba03be16580ef834603be5b180ef93b603be30080ef874e03be1d080ef86fe03be5c080ef8fea03be21480ef823603be06980ef81de03c6078838b80aa0e2e029838b80ea069a1bfc0bf06ff0a2c1bfc4ff06ff22241bfc28f06ff1f9c1bfc55706ff2e0c1bfc52906ff24ac1bfcad308190db6004836d82d60db605f836d86020db6373836d832a0db65c5836d84360db6564836d80ce0db6037836d87ee0db6087836d82120db600d836d83b20db629a836d8a7a0db61c7836d81360db637e836d972a0db65c0836d85ea2c5a1a3c009068f05ac1a3c421068f13dc1a3ca9105b32b245c542d7883a092a15ec32b17250ade49582b78bc20a5e51e8b82805736bc01541ad8b2a06b612c81ad84b606b2134cb8104d30a5c4ac400996da00220fbc4e303ef16642d841cd970a0736611863482e70954507400984d200260e68009801205ce3cf87c0801300240b9c96d02e705cc0fbc26903ef02fc0fbc1f7056f13bc15bc685056f2df415bc2b7057b1c5c15ec74b057b15f415ec3a105ad07360e682bd84d20af615e82d98f3e1f0215ec173057b002415ec1f7057b20a415ec96d057b13bc15ec685057b2df415ec57d057b0af416cc8fd05b30e8416cc38b05b3167c16ccb8105b312ec16cc8d905af196416bc4250b610af613482b78f521f020e6c173039b13bc0e6cb93039b09a40e6c1f7039b00240e6c96d039b05cc0e6c1cd056f1e7c3e041cd8d0a07365be81cd817e07363e081cd8f5207360e682b78c9a0ade474853884d305cc134c4ef04d30024134c82904d302fc134c1f704d323f4134c6150501081e57e88ca83ef00240fbc82903ef25b40fbc17303ef1f2c0fbc4ef11f9073614081cd957627d20d6c36d062d00260b98009801206b651a81ad97162c6a0c6c0bf031b281449c400982d600220bdcb8302f70c140bdc54502f715440bdc55302f72bb40bdc46d02f72da40bdc85f02f7192c0bdcb8102f70b640bdc81d0fe100260fb8009817e00260b9800982f60026004818d8b7a06363e0818d835a063643a818d8f520636277818d9576)) (q (ReplayFast.packedGroup 6 0xdc64928371940e0dc63e5837191ea2df21b6c89d11610c9e193840286571bc420142ef8ffe100a101c5370407080c29a42bd89c210aa14bcaf7052f215c24b428394da0a0e5b1828394920a0e111828386760a0e25d82ee840713ac294413b94a61bd209cc52d0d09022e4d58484808b0114045cb85011705bc18c404582d601160458045808a04e636e8139904e04e65b7813990461612022c637008b02fc02240fb84060bba022c0fb008b022c022cb6f008b011409cc18102732df409cc28102730a1c09cc1a10273063c09cc247027319ac09cc225027304ec09cc28302732e4c09cc1390dd90a0e39582828277022c09dc0450277060409dcb7d02770a0409dc1a302772e2c09dc89b164904e657a813995ee0a5a07dc08b01f7011407dc0bf01f504c63848b6281f72dbc07dca6d01f7209c07dc18101f72df407dc28101f70a1c07dc1a101f7063c07dc24701f7181407dc22501f7294c07dca6301f71e0c07dc53901f7271407dc9f701f70e0407dc48b01f72e4c07dcb8101f7192c07dc98501f7094407dc20b01f71a34066c2cb16c502e65b78318811705ac045c31901170114045c825011702fc045c28701170a04045c18101172df4045c13901172e2c045c609011728d4045c9c50117229c045c2bd011702fc045c28101170a1c045c13901172e2c045c18101172df4045c89b01171824045c1a30117294c045c48b01172e04045c6450117022c05cc2cd01732d8c05cc20f017317bc315408b8012022e0b5808b817e022e476808b9176022e1fb808b951a022e087808b81d21aca022c04501172e14045c16f063101160b5804596de01162b880458012011604580458b160116098804596de01162c48045808a02e60cf80b996fa02e611280b988e602e621480b9848e02e60cf80b996fa02e61128a48808b0024022c08b008b162c022c131008b2dbc022c589008b1524022c57f008b0db4022c0c9008b02e4022c0cd008b09cc022cb7d008b19ac022c605008b229c022c04501f703ec09dcb830277089409dc47302770f9c09dc9af027704ec195c6b306572e4c195cb35065722e4195c34106571784195caf306570d0c195c31b065717441944225875208961d08225924a0896503822592e22e2a022c009008b0334022cb7d008b229c022c0b9008b2dbc022ca6d008b2974022c32b008b11cc022c475008b0114112c3e7044b14fc112c13b044b1acc112cb93044b2404112c22506e311041b8c1c906e30abc1b8c85f14310db61b6837181160dc65b78a5486db022c1b6c13106db16241b6ca5d06db0cac52443478c960d8a195ca6d06570ea4195c3a106572494195cb8b065725c4195ca0706572df453d42d783fa2d8a123c1a3048f0654123c19f048f216c5be42418c921e4a098cb6f0263022c098c58b02630024098c0bf026305ac098c1090263010c098c571026304c4120c241048f091c16bc42908e5091e004824782d6091e352824796de091e0cf824796fa091e0d182478752091e1d08247924a091e50382479716091e4ab82479136091e09b82478d8629a2120c16b0483162c120c0bf04830424120c04304830654120c1a304832904120c589048329b4120c53504830024120c16b0483294c120ca6d0483067c120cb7d0483229c120c58b048302fc120c1090483010c120c1950483068c120ca41048309bc120c18f04832094120c10f04832dbc120c5890483152c120c54904830ea4120c3a104832494120ca0704832e2c120c9c504832b34120c9630483122c120cb8104831a3c120c53d04830e24120c0d904830c14120c9f704830e04120c6b304832e4c120c8c304832a7c23c4131801204c604581318b1604c60b58131817e04c608781318a9604c64ed8131849604c64928131874e04c61c78131875204c61458131827204c65c58131904a04c60848131808604c65b781318b1204c62a481318afe04c616b813181f604c65c1813184a204c65c08131848204c628f81318262091e3258247955a091e2f0824789122c0a120c0bf04830a2c120cb8304830944120cb8b04830024120c16b04831a94120c82504831a14120c21b0483088c120cb7d048301ec120c681048329dc120c89b0483281c120c8f30483091c120c9cb048322ec120c96304810b5e12e82d7904a0b5e53682d794ba0b5e52982d794c60b5e53d82d784360b5e11182d78a7a0b5e5be82d780ce0b5e04a82d78a520b5e04d82d7940e0b5e37e82d797260b5e56682d78c9606ea098c00902632e4c098c13105af153439640fb8a9603ee00480fb885203ee22780fb88f203ee57b80fa8117022c31b42d596de0b5649582d5924e0b565c982d58efa120a045cb6f0117022c16aca6d05ab2cac4d542bd96de0af659589aa8273002409cc16b027302fc09cc93902730e8409cca9102730fc409cc07f05ad04de0d7822c826326bc098c45502632cd4098c5a10ba903be5a880ef94961392045c0ef011718dc045cb6f01170af4045c71501172994045c7a9011723f4045c79f01172e2c045cae501172bb4045c3a1011713f4045c46d01171b4c045c14301171de4045c137011705bc045c131011704e4045c2d5011705e4045c92b01170c4c045cb5501170dc4045c5a10117022c3864137874204de27e8137828604de3bc81378da604de4ad813792ce) (q (ReplayFast.packedGroup 6 0x2df415dc0090577199415dc9710577169415dc2bb0f5508b6004822d970a08b65b7822d903608b64c3822d88da08b613e822d885208b6536822d810608b64d7822d800208b6598822d843608b6037822d8b4208b6521822d883a08b6209822d821e08b63a7822d931a08b600d822d970208b60da822d956608b65c9822d96c608b617a822d867608b6298822d88aa08b61c7822d946e1022041c00901070004041c27d01072db4041c9a1010711bc041cb2b010729b4041ca0d01072e14041c81b01072974041ca7b0107086c041c22301072df4041c067010701bc041c91901071c14041cb8b010713f4041c083045b25b448f40838012020e00080839342020e5b680839656020e536808385a6020e49c80838136020e0d580839706020e0f280838e9e020e15e80838076020e041822d972a08b6286822d814a08b215ec09b057b2db415ec9a1057b002415ec001057b2cc415ec5a1057b09dc15ec939057b06ac15ecb83057b18cc15ec1e5057b288c15ec0a5057b142c116c14315a106ae5b681ab966206ae4c481ab95fe06ae18a81ab972606ae53e81ab863606ae28881ab95d606ae55a8700830328c43d9417b8b420c4a090ca330f41047e27088d08237294c08dca630cb502ee40583e4808b04d415e4009808a002600480bb830202ee05d811b985e046e0078b8a81a30a5c5c940bb8176034626780d18f3e03460b580d1899e034602280d189de034653d80d18012034621280d1823e03460c080d1823603460688121823a04861fb812188e6048627b812189e204861d48121874204861d38121817e0486412812196f60486140805796fa015e5c580579136015e30480579176015e0d08057938a015e166805780ae04865c081218e6204865b1808a80af2e2c02bcb7d00af182402bc89b00af042402bc98d00af0f1c02bc10f00af0cfc02bc0e300af0d1402bc05700a5047e022811f8b46034626780d1808a034621280d181a2047e27785b081a305ac068c0d1023f2e4c08fcb65023f011408fc545023f154c08fc181023f002408fc425023f046c08fc3f7023f11cc08fc4f7023f13c408fc3a9023f0e8408fcb8b023f02fc08fc957023f278408fcb81023f042408fc98d023f010c08fc005023f048408fc71d023f01ec08fc825023f2bb408fcaa9023f01d408fc9ab023f2df408fc485023f254408fc8ef16c503460b580d18302034600480d1808a034621280d1823603462a980d18c92034600180d1886a0346068811f8a8a047e05d811f87ee047e239811f89ee047e278811f8752047e1d0811f931a047e5c5811f9702047e170811f901e047e08f817b8f3e05ee277817b94f605ee5b7817b932205ee5be817b8f2a05ee44d817b8c1205ee453817b8f2205ee529817b8bee2cda08fc19513b502ee0b580bb817e02ee05d894881e32224078c31701e32e04078c9db01e3068c3b140bb823e02ee00480bb830202ee1fb80bb808a02ee21280bb88e602ee1d480bb88f202ee0bd80bb904a02ee27b80bb817603c627880f1971603c622e80f1817a03c63ae80f183fa03c60d180f1850203c628e80f193b603c614580f18aa603c612e80f18c9203c60d580f1972603c65b280f18c9603c64c380f181e208b6165822d970608b644a822d8d7a08b6358822d8a4a08b612b822d91e608b658285c882f7047c0bdc00902f706040bdc3f702f701140bdc42502f711e40bdc47302f7028c0bdc3a902f725740bdc4f702f702ec0bdc4f102f70e9c0bdc32302f72e2c0bdc75502f705840bdc46302f7043c0bdc04f02f700e40bdcb7d02f7226c0bdc17b045b29ac116c631045b08b4196c137065b000c196c1a3065b11ac196c51d065b0a2c196c553065b0a3c196c649065b2e04196cb93036b2d944f0417b832a05ee2778a36823f02fc08fc045023f2e1408fc825023f047c0bdcb8102f705ec0dacb6f109d05ee08f817b970205ee5c2817b904a05ee022817b884a05ee277817b96de05ee1c2817b8b6205ee1cd817a823f2e1408fc11f036b20940dac32d036b2e140dac009036b06040dac3f7036b01140dac425036b11e40dac389036b0a2c0dacb93036b192c0da432d83460cb60cf832d94121d7208fc0bf023f2e1408fc009023f060408fc3f7023f011408fc425023f11e408fc32d023f2e0408fc80f023f13ec08fcb93023f0dc408fc76f023f047c1cac649072b154c1cac4ef0b610dc65c2837196de0e6a196c195065b2e14196c009065b0604196c3f7065b0114196c425065b11e4196c687065b0a04196c28b065b0e24196cb83065b154c196c255065b2e4c196c857065b2d94196ca59065b0e6c196c91d065b2b2c196c439052d047e182811f90a2047a0a0c31b0283199c0a04181899e06061b88181872a06060b5818196de06060048181808a0606212818188e606061f88181904a06060048181808a060621281819716060651a81818f9606060c0832d96fa0cb6274832d817e0cb6140832d95760cb60d1832d831e0cb6520832c872b01141cac195072b20941cacb6f072b0e541eac90507ab28c41eac0bf0f850e560ca8395808a0e565c58395946a0e563e5846a871b16c41c6c2c904450e2e1d0838b924a0e2e1d48a06871300241c4c425071303441c4c55507132c9c375437187520dc65b78371808a0dc641283718742) (ReplayFast.packedGroup 6 0x4461fb81118362044605b81119656044659b81118712044621781118b5e04460c68111885a04460078111882e044634281118f7204465c0811192c204465be8111914e04461618111822204f6563813d874a04f6334813d862204f6127813d891604f653e813d857a04f655b87da82232dbc088c38902232cac088c5af02230b4c088c8a702232e04088caed02232ab4088cb9302231424088c9f70223086c088c223022301ec088c111027b2e0c09ec42b027b079409ec4bb027b127409ec579040504465c0811196de044659b811190a2044657e81118916125206ac09701ab0d1406acb6f01ab002406ac81b01ab020c06ac4e701ab132c06aca3101ab02dc06acb2b01ab0e2406ac5af01ab0e8429a40b7935e02de4d08a90812f0d1404bc301012f0adc04bca6d012f2dbc04bc009012f206c04bc083012f283404bc0b7012f2a4404bc9a1012f044404bc3f7012f0b4c04bc685012f1ee404bc2a3012f2df404bca63012f025c06ac5b101ab04f406ac0d5033b2e040cec3c3033b1e540cec595033b27dc0cecb83033b240c3c240d59522035608480d581aa0676505819d949206761aa83c6827b2074457409794da025e16980979522025e5b780979036025e59880978b42025e04b813d970204f61e1813d8f2a04f64fb813d96c604f6141813d843604f619d813d8f5e04f61d4813d97e604f603d813d8a5204f63ed813d893a04f632f81ee812f294c04bc3f7012f2a4404bca6d012f2dbc04bc81b012f025c09ec391027b120c09ec783027b035409ec005027b29f409ec65f05e9044653681118012044640d811189ce23f206ac10901ab282c06ac353078d02de5b780b7868a02de18080b794da02de00480b7903602de4d780b787aa02de1fb80b7816e03563a880d58742035620e80d58826035619080d5931a035653180d5970203563ca80d58d0a035647e80d596fa03562748790816f0f5405bc3f7016f2dbc05bca0d016f0d1405bc2b7016f0cfc05bca6d016f002405bc81b016f020c05bc2d3016f298c05bca53016f04f405bc18d016f10b405bcb1d016f105c05bcb81016f0f0c05bc795016f144c05bc9f7016f144405bc329016f086c05bc283016f0cec05bc067016f01bc05bcbf3016f1dec05bc49d016f0d4c05bc111016f02dc06acb9501ab03540cec0df062d04f6041813d868a04f615b813d96de04f6506813d87aa04f6151813d94a604f6531813d94da04f6342813d96fa04f6004813d8f7204f6169813d87ee04f64d7813d903604f6598813d835604f61c8813d899604f6241813d874a04f619d813d827a06765c0819d87860676245819d8f5e06764fb819d8a5206763fe819d8fb6067610d819d893a06760ce82d580f607be45581ef84fe29f209ec783027b0e8c09ec939027b0e0c09ec0dd027b04f40f7c1a103df0b540f7c9cd0a1904f610d813c83572dbc0d5c009035726bc0d5cb31035716840d5c08303570d140d5c30103570adc0d5ca0d03570f540d5ca530357298c0d5ca6d03571a140d5cb7d03571ee40d5c2d3035725840d5c3f70357206c0d5cac70357025c0d5cb8103570f0c0d5c7950357122c0d5c513035727dc0d5c32903571e440d5c21b0357088c0d5c7af0357010c0d5c067035701bc0d5c7db035704440d5c1ab03df179c0f7c1ef1705025e563809788da025e4aa809787ee025e5b780979036025e08480978086025e3b08097812e0dae3ed836b8cc20dae1be836b86d60e4e5c1839396022e62151c2a307270e4c5ae43d594da0f5600483d590360f5627388fc85eb1eec3ed42b796de0ade00482b790360ade17a82b794620ada180c301068b0d141eacb6f07ab020c1eac429072b26ac1c4cb2b07132cdc1c4c4ef070b10c42d8432d865a1b9a1b8c5f906e3253c1b8c22d0b010d165c5833f94da0cfe004833f8d0a1aa2196c09b065b14f4196c4b3065b12f40f042f580120bd640d82f594620bd63d482f58f660422166c81b059b0c84166c37d059b120c27342bd8f620af615e84f4859726bc165c5ad16550af655a82bd8f620c6a116c075045b2df4116c07b045b2684135420d943a24ea066c761012f083406640838012020e00080838172020e0418097941a025e59589aa810708b4041c083012f025c15ecb8b057b0fc415ec3a108e5025e5c280978172025e04b82bd87ee2b2204bc009012f206c04bc0b9012f000404bc27d012f025c15ec2bb057b2cac4d542bb94da0aee52982bb8d0a0aee10d82bb80f60aea04bc009012f000404bc0b9012f020c04bc313012f168404bc22d012f11cc04bc3a7012f11e404bc0a3012f206c04bc987012f09dc04bc27d012f043c04bc74f012f021c04bc01b012f025c15eca6d057b2cac4d5409788da025e11180978436025e51b809780ce025e5ca8097812e0af604d82bd944a0aca116c0b9045b08b415eca0d085108b64d7822d810608b6004822d84fa08b65c2822d903608b65b7822d948608b6214822d94da08b653d822d96fa08b615e822d845a0b2e5c582cb87420b2e41f82cb89420b2e14182cb89960b2e3dc82cb89d20b2e57682cb85961d82116c009045b2e14116c81b045b2dbc116ca43045b10a4116c27d045b26bc116c001045b0c84116c2bd045b29b4116c21b045b01ec116ca7b045b0aec11642bd87ee0af6232848c8577)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c02bc94f00af29b42f8400f80ae003e212800f801e06be0b581af812e06be53581af801206be5b781af80020e52007cb6f001d057652b840c801f015c007c545001f003c0aec05702bb10940aeca6b0729003e02b800f89de003e007815d97160576004815d8d0a1aa205ec4ef017b00243dc405795ae015e02b80bd82d6025a02bc057017b130c05ec4af017b12e405ec0bd02bb00240aecb8b02bb109c0aec6d90d5102f65b780bd970602f60b580bd80ae02f626180bd971602f600480bd902e02f626580bd810e02f605e815d817e057631f815d89720576257815d898a0576189815d92560576493815d8b42057657f815d835e05765c0815d891605763b0815c835f2e4c0d7c16b035f130c0d7cb8b035f00240d7c817035f132c0d7c087035f02f40d7c0bf035f18fc0d7c4b9035f12bc0d7c4c5035f05740d7c761035f122c0d7c387035f11340d7c601035f0ea40d7c52b035f14840d7c685035f2be40d7cb7d035f19240d7c89b035f0c540d7c33d035f08d418d415d817a0576004815d8faa057642e815d8e3205765be815d83460576488815d82ba06be53681af8a5606be14681af859611ca09cc0090273068c09cc7190273123c45c4137898604de5c58137801204de30781378cca04de42e8137897204de257813791722a6205bc4b9016f234405bc70d016f138430d40a3827219e202bcb6f00af015c051c0090147205c051c16b01471294051ca9101472e2c051ca350147021c051c47301470ea4051c0090147274c051ca3501471e7c051c817014702fc051c6a301471bfc051c0a3016f1f3c05bc463016f0b8405bcb7d016f18bc1bf40a38012028e40b80a38dba028e3fc8584810f0fdc043c3f509cd015e5b780578626015e112805782d6015e04b805787ea015e3a780578086015e05f8057821e015e07780578d4a015e0048057902e015e14b8057816e015e1d48057874e015e1c78057924a015e5c580578c7e015e02b80878852021e2098087883a021e529808794da021e44480878d0a021e3dc80879702021e5be80878916021e44d8087940e021e4e28087846a021e4b18087929604da02bc00900af05ac02bc09700af1a9402bcb8b00af18fc02bc3f500af1d3c02bc0bf00af043c02bc01b00af205c02bc47900af021c02bc29d00af2a5402bc54b00af015c051c58f014711b4051c2b701472e0c051c0a3035f2e540d7c1df035f1b643544137835e04de09b827f863609fe618827e856f2e0415bc851056f2bf4403429d856e002202bc0ab00af152c02bc58f00af1dfc02bc28d00af216402bc19f00ad0896077822582d6089604b822587ea089614b8225853a0896112860a856f052c15bc0750d510a76004829d8cca0a760b5829d812e0a761fa829d816e0a765c5829d8c1e0a7642e829d84360a76536829d965626aa14bca4914c10a0e00482838e0e0a0e38c8282816f05ac05bc0b709410a0e38d82838f720a0e5be828386520a0e275828380ea0a0e1a188d683df1e740f7426594ae1872127c6770fdd069610d81a589d622e20c8c191034b069419241ef90a60e6a0b7c5a10dd9048e0218b408147019c051c1230295022623c808988e60226051808981122e52077c16b01df05bc07741b184ba0a320b7c00902df1c440b7c00902df206c0b7ca5f02df1e8c0b7cb7302df05bc0d8c1b103df0a740f7c1ef049f1e3c127c6bf049f1b0c127c7db049f20bc59b41ef801207be41581ef906607be3ed81ef8d822cda0d8c00903631aec0d8c6b703631af40d8c78f03631f6c0d8c83b166d05be004816f836205be0b781ef970607be0088322836300240d8c7a30363297c0d8c81b03632dcc0d8ca01036327940d8c1b103df00240f7c6bb03df1adc0f7c78f03df20ac3ed41b196e606c63d181b1801206c64f281b1860a06c640d81b1940206c652f81b1970606c600481b18d6e06c60d881ef84ca1f6a0d8c6bb03631af40d8caa303632a6c59b41ab92be2e0209ccaff0ddd03be00480ef827203be40c80ef96e603be3d480ee833b2e4c0cec479033b10e414b41818dc2278a09eca4d171504e605f8139801204e640d8139946204e609e813987ee04e609c81818f5206063d98108827328c409cc13d02732e2c09cca5d02732dcc09cca430273124c09cc90d02730e5c09cc13903032df4045413d801204f640d813d812e04f60c0813d8f5204f20c0cb8b03031ea40c0ca5d030300240c0cb730303025c0c0c181033b068c0cec429033b0dc40cec3f5033b11cc0cec52d0f71060604b818187ea060652e81818012060640d818196e606063a78181808606065228181948206065be81818852060630388de827b002409ec3f9027b06043a740cd934a19b204bc0bf01070c64041c083012f033404bc097027b2dbc09ec389135504464d08111929e04461c28b36812f033404bc009012f025c088c81b022329b4088c245022323f427340cd96de033621480cd812e03365b780cd8012033608880cd94da033633280cd9036033653d80cd8f72033647e80cd96fa03363ed80cd95da033630280cc822329b4088c111027b2e2c09ec83f027b2dbc52141118012044640d8111832a04465b782ba81ab010406ac7b301ab2df406ac48301ab0c443344097812e03561a280d596de035600480d59036035604180d581aa) (ReplayFast.packedGroup 6 0x15e007805781461ee2018cb810063003c018cb75006301f4018c03100af1e7c02bcb5300af05c402bc87b119500c601880579702015e007805796ea015e004805780fa015e28d8057817e015e02b806f81de01be051806f80ce01be037809f81ba027e29a809f8a7a027e052809f817a027e37e809f8142027e04d809f8a26027e04f80cd8a32033611180cd819a04e61fa81398272052e2d0814b8626052e34a814b8b46163a09cc27105b503362f180cd88da033613882b2817b0fd40874031801e00c65ba803180fa00c601880bd8f3e02f644a86e08063003c018cb75006301f4018c51b006302fc018c0ef0063028c018c031017b12e405ec0bd019b2e0c066c21b019b087c066c779019b0234066c8d1019b07d4066c0cd02732e4c09ccaf70273211c09cc4671369033600780cd96ea033603e80cd8a3603365c080cd89a222ba018cb81006303bc018c00f0063028c018c53d0063087c018c09b006314d4018c0a500632dd4018c07d0063146c018c0bf0063015c018c0cd00632e2c018c93900630e8c018c6fd006300c409cc14b02731b8409cc4d30273281409ccb7902731ce446440cd801e033605180cd8436033600480cd833e1aa205bc1f1016f079c468407d80fa02de3cf80cc80fb03bc03ec00f00fb02dc03ec0dd00fb01d403ecb7d00fb01f409cc85102732e0c09cc0090273028c09cc85f02732e4c09cc0bf027314f409cc881027321ac09cc9f7027315240d840dd8012037603a80dd96fa037638c81be80c314d4030c53d00c3018446040b7816e03763cf80cd801e03365ba80cd8dc20a4a05bc00f016f01f405bc851016f2e0c05bc0ef016f028c05bc85f016f2e4c05bc21f016f086c05bc1ed0c4901f603e80b78f3e04e2051ca6d014713bc4a7407d82d601f2049c315012729ec5be407d801e01f65ba807d816e01f65c1807d934201f6049807d814601f6265807d898601f6262807d971601f605e807d80fa033606680dd94c608b205ec4b9017b12bc05ec9f311a9028e07780a3801e028e05b80a3817e028e4d080a39702028e02b80a387ea028e08780a381c6028e06e80a3817a028e03380a3814606060d78b8a817b04e405ec0b7017b2e0c05ecb81017b0fd405ec79d017b02f40c0c56303032ac40d240bd801e02f605f80bd934202f602b80bd821202f602180bd96ea02f607780bd8b1e02f656880bd817a06061d08b8a817b0ea405ec305017b25a405eca35017b0d5c05ecb21017b060405ec8bd017b07ec05ecb49017b08ec05ec2c7075502de00480b787ea02de00780b781de02de05b80bd80ea02f65be80bd8e3202f605e81bf899606fe26181bf898a06fe5c581bf8c7e033205eca57017b2dd405ec58f017b089456840b790ae02de52b80b7801202de05f80b780ae02de5c080b787ea02de08480b7808602de18280b7801e02de5ba80b781de02de11e80b7899602de26280b7897202de4d080b7817a02de3b080b7816e06fe0df81c5838a08863868221822a2b1205bcb81016f0acc05bc253016f09c405b40bd834602f605e8221947e0886110824f816e093e04a824f81220aca11eca57047b2dd411ec58f047b2b44112cb75044b1184112cb0f044b168c0bd41af96ea06be1d081af8a6a06be52481af89de2caa051c009014701d4051cb7d014701bc051c07d01472e0c051c3050147003c051cb75014703bc051c0a3035f08b40d7c24f035f19840d7ca6d035f29240d7c53d035f02940d7cb95035f077c0d7c513035f027c0d7c519035f2e4c0d7c64b035f12640d7c2db035f16dc1594139801e04e65ba81398dc20a4a09bc5a1026f1dbc59740eb95fa03ae57f84a2819b2e2c066c07b019b01f4066c075019b2df4066c99d019b242c066c609019b226c066c26b019b1d84066c5ef019b22ec066ca53019b083c4a140a38012028e03a80a38dee217202bc00f00af25b402b4093817a024e190828280af003c02bc6e900af002402bc66500af2dd402bc0570127132c049c4c3012712bc049c4b9012711a4049cb8b0127183c049c85d01271a5c049c0930147146c051ca6f01472684051cb790147242c051c0cd014718fc051c96b01472384051c23d01472df4051c8d701472e0c051c0a301d72e04075c4d101d726ec075c87b01d72e4c075c67301d7102c24c40938012024e007809380ae024e26180939716024e30780938dd2024e33280938d2e024e234809390ba024e1828093812603ae3ed80eb826e03ae3ef80eb970603ae0d78b8081270c14049c4b9012712bc049c1a3012704e4049cb8301272144049c8570127295c049cb81012702dc049c0eb0127150c049c0930561015e00780578dd2015e5ba805780ae089616882259696161202bc16b00af03bc02bc057044b13bc112c535044b1a14112c38b16f9015e007805796ea015e07780578ee2015e02b82259716089611282579342095e12b8b2a844b003c112c6e9044b0024112c665044b183c112c697044b2174112cb75044b223c112c305044b0894130c7db04c32684130c25d04c31f7c130cb2b04c32cc4130c81f04c32e04130ca6d04c31684130c82f04c3098413fc21b04ff2e0c132c1a111a90896007822596ea089600482258e3208965be8225844a0996595826594da29ea112c9a1001d06be075826480af003c02bc0ef00af)) (q (ReplayFast.packedGroup 6 0x2e2c0c0caad0303226c0c0ca97023503665be80d98c5603661fa80d9821e036606c8181849606061d48181874206065c58181844e060644d81818312060651a823482d715140b5c17102d72bcc0b5c16d02d715c40b5c9ab02d72cac0b5c16b03032e0c0c0c545030303740c0ca63030329b40c0c6dd03030fd40c0c179030315240c0c5f1030310ac0c0c223030321540c0cb8b03030d0c0c0c6d30303077c0c0c1eb03031a8c0c0cb6303030e3c0c0c3a703030d1c0c0c925030320940c0c1fd030321cc0c0c181031b03240c6c0c511dd060608781818516060637e840682db15140b6c0dd02db26ac0b6cb2b02db298c0b6ca6d02db15c40b6c16b02db2e0c0b6c6dd02db0fd40b6c17902db15240b6c46302db13140b6c19502db05b40c0c83f03031b9c0c0cb7d0303071c0c0c181031b2e2c0c6c733031b1c240c6c6a9031b076c0c6cb0b031b03240c6c363036d06265be818992a2062618d818993f21b1a0c0c54503032cac0c0ca6d030315240c0c57103032d8c0c0c343109905f6356817d809a279a0b8c545062505b65c1816d8dba05b61fa816d82f205b62a5816d8a9205b6182816d8c9605b642f816d837205b60d5816d970205b6213816d824e05b63c4898c82d71514495416784ba059e3da81678402059e10a8167926e18b20afc17502bf058c5ca415d8c56245a001cb8b00072e4c001c82500070574001c40900071924001c00302bf26b40afc2e10e690576412815d83de057603d815d97160576182815d96aa0576537815d82120576087815d8daa057600d815d810a05765ca815d865e0576032815d96fa0576503815d92c606220a5c4c50a6904f65c5813d8b8e04f209cc30502b904960be81258b760c9206bc0d7021d04465c181118dca044618d811195fe211a077c0d501df2e54077c3a701df2a1429c40bd901602f65c080bd824a02f622680bd8dfa02f632480bd874e02f60ba8474814b1e9c052c60d014b243c052c6270669027e5c1809f9702027e159809f813e029602b80a5972602965af80a5817a029657b80a5928e029605281cc81bb2dcc44540d5871e03562888538819b3bec31c40bd970602f642b80bd970602f65af80bd928e02f657b80bd911a0296357884681472dcc202409f8fd62e02040cb8301032e4c040c427010324bc040c081013f14a41fd409787ea025e324809793be28b2049c8490127126423c4083871e1bf203ec3f700fb0fd403ec3f105b101be021806f8d220422033c2e11651015e2b1886880630024018c817001f003c018c03100af2dd402bc79f00af0a4c370403180ae00c600480318062019e007806796ea019e07780678bf2019e13e806785460dd202bc00f00af2dd402bc06700af129c02bc4ef00af019c02bc79f00af01bc02bc05700fb002403ec03100fb003c03ecb7500fb03bc03ec07d01070ea4041c3a5010714d4041c5870107073c041c9d701071d9444a407d80fa020e5c18083801e020e5ba80838012020e03380839696020e5ac8083801e020e3cf836080fb003c03ecb7500fb002403ec03100fb015c03ec06700fb129c03ec79f00fb1c1403ecb8b00fb2d2c03eca6b00fb232c03ec0bf00fb267403ec49100fb214403ec7ad00fb233403ec20700fb2bdc03ec50f00fb1ba403ec00100fb2e4c03ec93900fb134403eca2100fb19f403ec80300fb1cc403ec48b00fb035403ec8f100fb0fdc3aa406f801201be388806782d6019e018809680af01f402bc05700cf019c037c00900df2e04037c00f00df2dd4037c79f00df11fc037c0bf00df0944037c8cb00df129c037c5a100df0004037c2db00df081425a40678062019e0b5809680af003c02bcb7500af015c033cb4b00cf00c4033c07d00cf02fc033c8cb00cf020c033c83900cf2e4c033c4db16a5015e004805781de015e00780578062015e051805796ea015e38280579716015e05f80579702015e037805780ae019e3328067812e019e169806782f2019e0b4806782da019e0af806782ce019e0e6806780ce2e4a02bc00f00af267402bc00900af00c402bc0a300af01f402bc7b900af02fc02bcb7500af1f6c02bc057012720c4049cb930127146c041406f801e01be051806e80fb003c03ecb8300fb2dd403ec07d0127215c049caf701272684049cb3701271ce4269408395ee020e465808280fb2e4c03ec00900fb00c403ec00f00fb2dd403ec70500fb2e2c03ecb8300fb2e0403ec99d00fb015c03ec66500fb01f4049c4a701272d2c049ca6b01270024049c00f0127028c049cb7501270004049c18d022101f6018807d817e01f60b5808280cf1444033c51300cf0024033c9f700cf0004033c21b00cf2884033c28d00cf019c03ec25500fb1c0c03ec6fd0b5101be007806f96ea01be004806f806201be4ce806f93e201be049837c80af002402bc03100af003c02bcb7500af1c1402bcb8b00af02fc02bc0ef00af028c02bc05700df1f6c037c25d00df1edc037c7b500df0b34037c00100df0b4c037c9f70519015e0048057801e015e05187b88063003c018cb75006301f4018c03100af1e7c02bc8950dc100c60188057801e015e5ba80578012015e03e80578a36015e051805780ae01be037809f9706027e370809f915e027e0088b7880df0024037c7ad00df1a14037c7db00df2df433740578012) (ReplayFast.packedGroup 6 0x1944030c06101e3000c078c54901e303c407ac37301eb1fb407ac4c501eb17c407ac38f01eb0e9c07ac32301eb2e2c07ac57101eb298c07ac30501eb03d40a0c64302831b9c0a0c5e502832e040a0c195028307240a0c80b028321540a0c1db02831b140a0c9c302832d5c0a0c0c90283050414540f18a8a03c601880f1800603c606c80f181e20546191815181ea0546508815190ea0546611815180c2054659581518ca2054653681518c8605462f8815197160546351815194c605465a181518bca0546362815193860546064815182a205b61c7816d874e05b60a0816d949e05b647e876082830c8c0a0c26f028309740a0c243028327a40a0c14102db2df40b6c16102d704240b5c037146d05465368151949205462658151938a05463b08151844605465278151812a24b2078c00301e31514078c0f102a3202c0a8cb8102a302ec07ac87b062503c603080f1800603c644a80f1860a02ea030c00300c30364030c54500c305e4030c88300c321fc030c9ab00c32cac030c65100c30c84030c3f500c30184078ca6d01e317c4078c32301e32e2c078c87b01e31a8c078cb8101e303c407ac73101eb179407ac89301eb0aa43ae40f1946a1d7a030c54500c30364030c9ab00c32cac030ca6d00c30c84030c00300c305e4030c54900c31fb4030c4c500c30c8c030c57100c31b9c030c16d00c30654030c1c900c32e4c030c21b00c3076c030c2f100c300b4030c03900c103662a280dc817b25cc5c140bb82ee0c8a040c30501031924040cb930103217c040c64b0103215c040c5d301031c2c30b40038a8a000e04080039726000e00180bb94de02ee42f80bb860a02ee32580bb8afe02ee15980bb90ae02ee5c180bb8a9202ee4d580bb81ba02ee18980bb965602ee2d080bb94da02ee16d80bb884e02ee0e480bb82a214f204fc25109b902060018081813e02062a580818a9202065378081860a020642f808190a2020605d8081810202f62ae8b66817715140bd409f8a8a027e001809f813e02ee53780bb968a0c4a04fc003013f027c05dc30514dd027e5c0809f8ac2027e2a2809f813e02ee20480bb8b420c4a04fc549013f152c04fcb81013f158404fc09b013f0ac404fc4351111026e1298a70800705e4001c6dd00070fd4001c9ab00071944001c09b000709cc001c10f0007000c04fcb81013f0a3c4db400381b2000e5c980038a96000e36e800382f2000e04d800384de000e1fa800384ee000e4ed80038c92000e2a480039356000e32880038b42000e001809f9016027e05d809f9122027e182809f9582027e2ae8080813703d404dc5490137151404dc0d901372e4c04dc9ab01372cac04dc17901371b7404dc09b013f194404fc5a1013f29b404fc003013f0fd404fc54b013f17c404fcb8b013f1a8c04fc09f017b09f405ec279017b063c05ec9f7017b043c05ec597017b060405ec0d3017b132c05ec43501e1027e0bc809f8a8a027e370809f8dba027e06c809f82d6027e4d5809f9656027e04d809f8ca2027e2d0809f94da027e5c9809f87ea027e2a5809f8a92027e10d809f8446027e016809f813e02f629480bd8b2e02f60c080bd8af602f625780bd8c9202f622380bd881a02f60f080bd816a02f606b80ee813f151404fc9ab013f2cac04fca6d013f05ac04fc223013f086c04fc02d013f1b8404fc0d9013f026c04fcb93013f035404fc549013f000c04fc3f5013f152c04fc1e5013f024404fc1e9013f077404fcb83013f02f404fc0bb013f224404fc305013d03d62a480f58a8a03d637080f581b203d65c980f582d603d64d580f5965603d60bc80f58dba03d604d80f594da03d600180f587ea03d62a580f588c603d60ca80f5907e03d626280f5865a03d637380f5906e03d65c580f5854a03d62cb80f591ee03d604a80f58e6603d621580f58d5203d60f380f583b603d65c180f5851603d605e80f581ea05c62a188908137151406e400390fa000e439800382d6000e2a280038062000e370800381b2000e5c980038dba000e1fa800382f2000e2a580038a92000e4d580039656000e32880038642000e53680039526000e2d080038be2000e06a80039716000e5a1800394c6000e04d80038752000e1d3800382e2000e0c080038a26000e294800390d6000e4fb80038676000e5c180038436000e449800396c6000e57f8003831a000e00181af819206be06281af8d8e06be5be81af8d3606be1708a06831b11b40c6c561031b06ec0c6cb81031b20f40c6c98b05d10606577853c82e32e4c0b8c0d502e30fd40b8c17902e3152c0b8c43502e319240b8c44702e310f40b8c78902e3035c0b8c06f02e326340b8cb8102e302dc0b8c53d02e3132c0b8c57b02e310340b8ca1f146d02de28980b793ee02de5ca80b7843602de0168222813729b404dc0d501370fd404dc47301370f7404dc47501372a0404dc9330137292404dc779013714e404dc1170137192404dc447013702dc04dc09b02e3017c0b8c78902e3035c5ca416b8a8a15c206cc54501b305c406ccaf501b32bcc06cc03101b31b8406cc6dd01b30fd406cc17901b3152c06cc9ab01b3037406ccb2b01b329b406cca6301b305b406cc16b01b3068c06cc19f01b309e406ccb7d01b301bc06cc62b01b303640c0cb810303217c0c0c80b0303122c0c0c5f10303))) (q (q (ReplayFast.packedGroup 6 0xde62ca8a5a86eb1e2428e437381920dce087829580061e5a120c29504830b6c120c24117010dc61fb88dc86d7162c24041f18b7a07c20b4c03102d32e140b4c169063108ee065823a83f707ec5c242fb8f3e0bea183c5a116610bd65c282f590a2224207acb9301eb2e0407acb8301eb218c18340538086014a05bc511016d03ae0758b80817f02fc07a423b8dc208ea03ac07505e90a9625482a485ab23145c94239903608e2168c2d517090a461688b8484d30fd44ba424f849e2e4a09cc857027107c640781f083f7209c0fd420d841a2e2a099c29104d103ee04680fa825f04bc09940a58dbe02921b2c449170901be0bc806e86c70fdc2ad435d80622a221abc6d100550d560bb87be869711b44d6400783ea001a0ccc009033306641a5c9c706972df41a5c0c9069718ac362434997060d2634d83498f8e0d263238844868f00ec1a3c0e302150d160bc834587ee0d163498108867f05e419fc6dd067701f4084433585da0cd61728774826b235409ac13511890cbe277832f832a0cbe373832f8572285a18acb93062b173418ac5cf062b157457442478a92091e0d086408147028c5c241fd848e07f60c781fd834207f629481fc86230e84188cb8b07810c061f78aa485f7209c1f5400783d2001a06dc0db0a490bd603d81ba85b7094449b407180fe01c2104c209132d0b6634187fc835b2e4c0d6c2e50359040e07f810282db264c0b6cb7d02db127c0b6c95102d90b564078abc85a32d9440242cd80fe25da163c97110e10b0e21a82c3882211da15ec3a9057b0e5c15eca6b011508fe5c5823f847e0622081c0cb020702d4081c10314e50aee55582bb92ae2b9a15bc5bf06510ace12682b384ce125a152c537054b14f4152c3a9054b29b42424119823a046608c8478854701ec151c62904350a7640982fa852f34ac14bc9351a510a5605a8a86852726a4598428592c6227a141c4b3109904f6170813c831b2e2c0c6c69b031b1a840c6c2e1031b04f40c6c951031909fe4d5827f94c62caa13ec9950a4d09e61df8279879609e66d782799b8a09e66ef8279879209e64948279930609e62288b8284ef3be413bcef104ef3c3c1ae427182f2188a135cb070a49078e0f1826b84ce09ae41a83ac84ab063c4fe422d860a08b6065822d8f1208b640e80bc81eb032407ac0c501e904b612a8854810f00fc043c19703b5019e02680679716019e01f806796fa019e44d80678b7e019e47d806791b6019e1318066801f2dbc007c043001f00fc007cb57001f2df4007c62b001f0134007cb8b001f226c007c471001f2c2c007c70f001f1f44007c00f010f26ac043c6c7010f0744043c12d010f0004043412d809a04b65c5812d965604b6189812d864204b65b1812d84ce04b646d812d85c204b61b2812d858e2bc2043cb57010f2c2c043cb6f010f00fc043cb7d010f18ac043c7d1010f003c043c9ab010f1b1c043c043010f0134043cb8b010f226c043c471010f0744043c26b010f0604043c179010f04b4043c1a3010f00e4043c049010f13bc043c6e7010f086c043c0d5010f0cb4043c02d010f2e54043c447010f021c116c3a9045b052c116ca35045b13045724087807e021e5be80878c56021e5ab8087801e021e4d580878d8e021e0218087809a021e5c580879136021e238808783a2021e0c0808782f2021e54480879616021e387808784e2021e59b808794a6021e46d8087810e08b6594822d90ca08b2138c5a104e32c74138c8b3090909ae026826b971609ae486826b8f0209ae14a826b84ce0b82130c4c511a5095e20d82578822247212ac62b15b5093e21a837884870974144417d874205f61f8817c847b032411ec0c5047b2bec5be423b82f208ee05a8200845b0b84115c26311f508a649b8b7c83072e2c0c1c9630307269c0c1c89703071b240c1c8fb0307060c114c8bf04531a64114c69f11c9089623e8225979e11da10ac22b042b08a410a42218a6a088625d8221896210aa10fc2310c3d085651a82148383070410fc1d70d8d08561708ae4840f01945be41fd874207f616981fd83fa2022102c397145908062838a7283cf13f40f3ca4903cf13bc59541dd83ce07760ee806283fb14240fec4b10a6d07ee42b89be83e32d944cc41ed93e226aa0f3c66700c5077632b81ba839f2b940e4c9250f05071e5c181c78856071e21381c794da22820e2c86d170506fe12e81bf8f5a0a12017c3bf005f0f2c017c4bf005f378c017c59d005f3914017c73f005f0f14017c7dd005f36bc017cdc5005f377c017c56d005f3904017c737005f0ef4017c34d005f3bdc017c02f037f39240dfc741037f1d340dfc7e3037f004c0dfc7d9037f1d140dfcefb037f1fa40dfc0cd037f0ce40dfc34b037f0eec0dfca47069106ee372899a8373106c0dcc41103732e4c0dcc6490373195418b40458972011602288d0836f29b40dbc4ef0dd9028e3d480a2836328c43d041af82f206be0bb8a6e831b227c372418193562b720bdc4c513a905c64d58b0882db27e4366400396de000a0a8c07b02a31b144d5414193561b1207acb7d01eb18ac362409b9702026e5c9809b81360ac2078c9a901e3199c3624061932a159a001c00300c305dc03040d996fa03664d5815c80c30fd4030c54500c300c4030c0d900c326ac030cb2b00c329b4030c32100c3) (ReplayFast.packedGroup 6 0x58618b8161867a058620d81619426058623c816188e605861a981618b8a058618581618aea05865c58161972605862f18161832e05863728161874a058657b81618502058653a81618bf608420a9cb8102a722a40a9c07f02a71be407ac7ad050d030e0bc80c38dc2030e36e80c3910e030e11a80c387ea030e54580c386e6030e08780c3816a030e06580c396fa030e2bf80c388da030e1fa80c38142030e18b80c38706030e06780c39726030e2f180c388ea030e25580c38742030e5c580c38c56030e45380c382e2030e47780c38b96065a050c555014310440ce405588da01561fa8055817601562b280558542015608780558f120156208805588f2015621c859a80a702ec029c2ed00a708ac029c3f500a70a54029c17700a70dcc029c23500a702ec029c2a100a72e04029c0c900a70424029c01b00a7030c029c16100a7065c029c59f00a70e64029c4ef00a70e9c029c0a100a7170c029c15300a70e3c029cb9300a70e7c029cb9500a715dc029c30f00a70154029c30d00a703d4029c1eb00a707c4029c6db00a7193c029c1d300a508d61fa82f684572ddc50d419789de14f2097c169025f19bc097cb7d025f01e4097c07b025f065c097c65f025f0cc4097c12f04570ccc115c2350457148c115c49f045708ac364436b80060a321a4c0030bd90cfe576833f82ee0cfe1e3833f97020cfe556833f8bb62e4a17dc35d0c550bde001858e85d305a46a142d790be1052155cb8505571e7c1cd42a990360aa63cf8b6085470b7c191429f87ee0daa14ecda7053b070c6d24285817e0a02105cb810417204c099420588da08162b08ae683ff0bec5c24167904a225209ec6e5027b2e2c09ec89b027b04c409ec603046904c634d81318d4204c609e86e482232544088c9ab02230a141e14031806204463708111822204c60bc813196de04c60b3813189a204c65c08131970604c641281318dba04c603e81318f2a04c60ff813196fa04c61058131956a04c609882059502081619f8205874208160648205816a08160658205971608163248205842a081623c82058dca08164d7897c82632df4098cb6f026301f4098c1310409082e14e83ac82631b84098c179026302d4098c0cb0263040c098c64902630ea4098c3a1026312ac098cb8b0263022c098c131047908160bc820589a208165c08205956a0816021820596de081603e8205970608164418205904a081636e8205821e0816102820b8fca082e174820b8346082e0ca8766840b010c102cb7d040b05e4102c4d1040b2e04102c825040b0c8c102c883040b21e4102cb6f040b0cd4102c951040b036c102c2050417082c14fc329053f122c14fc709053f135414fc9530ed1082e536820b96fa082e153820b853e082e151820b832a27fa102cb6f040b1b84102c07d040b2e04102c179040b26ac102cb2b040b1554102c67d040b200c102c48b114d036e4d180db81b6081642582058d5e081617b8b3683ff2dbc0ffc17903ff1b740ffc6e103ff20940ffc87903ff220c0ffc16703ff04440ffc32303ff13440ffc07d03ff2e040ffcb8303ff07fc102c19f040b0314102c077040b118c102c9db040b0a04102c2e9040b0424102cb8b040b2a0c102c987040b28d4102c215040b2ad4102c45d040b1b94102c0db040b122c102c2a9040b0aac102c9ab040b0814105c2cb04172cac105ca8d041713bc105c85511e507fe5c081ff970607fe3d681ff910207fe5be81ff818a07fe03b81ff821207fe5c581ff950607fe4c381ff842a07fe10481ff956a07fe4d1869c82cf04440b3c17909b504465b78111872a0446412811190f204465c981119706044657b8111928204461e081119106044637081118dba04460bc8111875604465c081118f0204465c1811195ee04461d681119552044616b8111971604464d58111877604461ea811194da0446105811183fe04464de811188c604460ca811196fa04463158111869204463238111953a044608881678ce2059a1eac3bb16c50b5e4d582d787420b5e0be82d787760b5e25082d795020b5e26582d780860b5a1d6caed075b261c1d6c4cb075b2e2c1d6c9ab09410eae5c983ab872a0eae5c183ab95ee0eae41283ab96de0eae55683ab836a0eae35383ab87560eb657683ad97160eb653683ad94fe0eb626584fc872b2e4c1cac179072b0f1c1cacb81072b2ab41cac3c1072b20941cacb6f072b26ac1cac39507590f1e16f8322878726ac1e1c62b0ee50f065b7807c87772cdc1ddc87b06450eb655683ad904a0eb637083ad82f20eb65b783ad836a0eb657683ad97160eb626584a087572dbc1d5cb3713550e960d183a5832a04821d1c10d07472f3c089439594622bb21c9c003138d0e46320839185120e4612e88008717371c1c5c6d113050bc605682f181660bc605a898c82cb0bc40b2c165064505763d6824281e30ab4078c8e3056100265988009801203c618c80f1864603c636e80f185da03c649f80f18c8603c60ae80f196fa03c65a180f1926e03c64e180f181e20e2e12e88e68713132c1c4c4c315c908de11b8ae4870f26ac1c3c15d070f067c5be438594da0e164d58b2a850712f4141438387c60e0e2af858e86ff1a8c3ae42bf8eba0afe3b382bf857e2a82090c6a3024101c6038831686fb0fdc573437997260de62e78379922a)) (q (ReplayFast.packedGroup 6 0x8dc03ccaed00f30c6c03cc6e500f32aa403ccb0700f3001c4234065808201963d48065910601963cf806589de0196029806580ca01e61fb807980f203b65c580ed97e603b65bf80ed897603b625880ed942a03b63bc80ed80f603b6076818392aa060e4b0818382d2060e0c7818395aa27b2076c17701db2a14191407982d201e60b6807980ca01e60208079910601e60bb807992ae01e64b18079864601e626880798bb601e65c08079970601e634e8079920e01e6321852280cb05a4032c04100cb014c032c4cb00cb13bc032c88300cb2214032c82500cb05dc032c32300cb1344032c5db00cb26ac032cb8100cb2e0c032caf100cb1eb4032cab500cb0cd4032c52300cb1f6c032c78b0d8901060b68041904a0106020806596de2252020c19d00832df4020c6dd008305e4020c1bb00830104032c0c5021101060bc8041864601060ce804196fa010636e80418376010630c8041810a010636f80418daa01060cb804183060106277804180a601062658041904a010602080659506019601e8065974a01965148065806e01965c58065834601963c58065876201960d38065850201963278065946e0196032807980f203b638d80ed813203b604480ed81da074e4d781d39702074e31e81d38916074e35c81d394a2074e06a82ce8377014c0ddc58d006106760bc819d83060676029819d833a06ee30481bb971606ee5f984e8833b06740ddc88703771b740ddc1790377065c0ddc183037705b40ddc4ef0377014c0ddc82503770c8c0ddc1bb03a70fc40e9c0db03a707540e9c1d903a7068c0e9c71f03a7088c0e9c28103a70a240e9c9db03a71e240e9c0cb03a709740e9c2b903a7074c0eecbf308e9076636e81d982f2076626581d9904a07660be875c83ab05e40eac4cb03ab19bc0eac71903ab1f6c0eac7b303ab1d740eac76903ab2d040eac4cd0f3106ee02981bb837607562c6803083772e2c0ddc16d037705e40ddc323037706740ddc88703771b740ddc1970377060c0ddc4ef0377014c0ddc4cb037720940ddc0db037706ec0eac1a303ab1c640eac78b03ab1c7c0eac22303ab0a040eac28903ab276c0eac78903ab032c0eac25d03ab0ae40eacb8303ab074c0eac27103ab11d40eac9af03ab0ea40eac09303ab258c50341d39706074e26581d381a6074e32481d38882074e08581d39726074e0ec81d39262074e57b82c08377132c0ddc75d037707540ddc463037728ec2da419d8dba06760bc819d83060676029819d89960676412819d8e2606760ce81bb8eba06ee0ec81bb8376074e54081d38212074e5f981d3971608f20ddc05303771634018419d8dba06760bc819d80860676304819d971606761f8819d97e62a020cbc003032f05b40cbc825032f2dbc0cbc0311129060e0b68183904a060e370818396da22520b6c2ed0185040646c8101919e018a061c1770645018e46c8063969a24ba02ac0c50a39014e0b4805380aa014e412805380c6014e02980c389de030e5a180c393561b12031cb6f00c7018c061c1010187030c0b6c05502db20940b6c17702db0c8c0b6c2ed02db0e740b6c59f02db0b1c572410182d20406031810196de04060618101820205b602a816d904a05b60bb816d864605b62c2816d85da05b61ce816d8b3e05b61cc816d89da05b6277816d875205b61d3816d871e05b65c5816d82ba05b6351816d968605b60b5816d96fa05b644d816d82da060e47d81838bfe060e13189e882d718640b5c19f02d703140b5c08502d5018e0b4806396de018e06180638202018e02a8063904a018e5c0806382ee018e151806382a6018e26880639706018e17680639726018e44a80638456018e3ce80638f4e018e2cf80638732018e276806389de018e1d480639716018e15d80639686018e0ee806380c6060e0c181978192065e56a81978376065e08781978cba065e147822882c305dc191415d92ae2a9a0a9c177064504065b7810187ee0406277810187ea040641281ce80ab015401840ed962603b608580ed8c320572061ca31018724942cf409382d2024e06480938f12024e39486c680ab1b8402ac87900ab221c02ac88300ab1b7402ac17900ab209402ac0bb00ab08d402ac3f500ab11b402ac57f00ab0154049c0c30127136c049cb930127036c049c15301270404049c25d0127272c049c489012703b4049c37b01270cf4049c41b01272bd4049c09305cd04060bc81018dc204061fa81018dba04064438101846a04062bf810181b604064418101818604060a98101820205863c4816181760586008828682a70fd40a9c57f02a7036c0a9c4db02a701540a9cb8102a702ec0a9c61902a7043c0a9cb7d02a71e240a9c0cf02a711d40a9c4ab02a505763548b4682a724940a9c3a902a700440a9c3a102a7229c0a9cb8b02a70af40a9c32f02a7022c0a9c2cf0ae5036e08c80db8822036e27785b0818705e4061c6e101871b74061c88701872094061c235018715fc061c05501872e04061c3f5018702ec061c8790187220c061cb830187030c06dc0c501b7067c06dc10901b7147406dc15d01b72a0c06dc0db0411030e5c180c382f2030e37080c38dba030e44380c3904a030e11a80c38afe030e02a80c388da030e1fa80c38176030e43c80c396fa030e06181538202054e05081538f12054e084815382a6) (q (ReplayFast.packedGroup 6 0x18e36e8063828a018e0b0806380c605b65c9816d83f605b655f816d970605b65c0816d8c820e1a031c16100c70234031c82700c71b74031c14500c7223c031c30500c7018c0b6c16d03072afc0c1c64b03070ac40c1c0f9050d018e0b08063811a018e36e8063904e018e0a280638146018e4478063860a018e236806395ce018e2658063924a018e29b80638406018e2d9806282db05840b6c08d02db1b740b6c82702db05140b6c88f02db0c140b6c16d030721440c1cb83030717b40c1c16f039d05b60b0816d811a05b636e816d904e05b60a2816d814605b6447816d860a05b65c0816d82da060e2658183924a060e0e481838a6e060e101818389c2060e275818384aa060e07c80f082df29b40b7c4eb02df13bc0b7c16f0e1905fe1d4817f97e605fe290817f971605fe48a817f8c1e05fe22a817f8c9205fe1b6830882db209c5724161904e05860e781618b5607b20a2c14502c305a40b0c6dd02c3067c0b0cb7d02c3198c0c04145811a051636e8145828a058614289aa828b000c0a2c007028b209c0f6413982722e0a046c169011b02340a2c385028b26ac0a2cb4315b1050616f8152825305a4094c07b028103b60b480ed8f1603b636289aa811b05a4046c4ef011b26ac046cad9168502260b48089935e022642a86c680930124044c3a7150102160428089946e0226044808d871e01e620d824a80eb0fd41aa405396de2b92003c825000f014c003c4cb000f0104003c885000f01d4003cae5000f05a4003c00700f3000c03cc4ef00f3014c03cc4cb00f3010403cc88300f31ea403cc07500f326ac03cc4b900f3130c03cc79f00f3019403cc18f00f3067c03ccb7d00f301e4046c5b1011b2e2c046c177011b0fd4046c41b011b0604046ca07011b1b8c046c0c9011b0dcc046c3a9011b0a1c046c07f049501e632c80798752281a03ac9ab00eb05a403ac04100eb221403ac88300eb1e7c03ac4ef00eb014c03ac82500eb01e403acb8300eb01d4046c6c5011b01ec046c8b5011b12bc0b0407582d201d60208075910601d6003807589de01d63cf8075811a01d60328075833e01d65be80758bfe01d60298075828a01d603c8075970601d62f68075910a01d60b68075899601d64128075819201d63cb807580ea03b614380ed8e4a03b600280ed84ce03b612680ed84ba03b612d80ed970203b6076812991a204a60fb8129883604a60bb812996e206b2076cb8301db2bb4076c2e701db11b4076caad16d1023603c808d97060236020808d910a0236029808d89960236412808d80060cfa03cc16900f3010403cc88500f31e9c03cc79d00f31ea403cc88300f31e7c03cc4ef00f3014c03cc4cb00f3209403cc079011b050c046c003011b08dc046c08d01db01ec076c6c501db1b24076c2310dc902360b4808d899602363bc808d916e02361d4808d97e602365be808d831a17fa03cc16900f3001c03cc04100f3220c03cc79f00f313bc03cc06500f3067c03ccb7d00f317fc03cc6a100f301d403cc6c5168501d6003807589de01d602080758f3e01d6441807580ca01d60cf807596fa01d6442807580a601d62658075904a01d64a88075846e01d6261807592ae2e2a032c16900cb0a04032c21b00cb03244c7400782d2001e03280079726001e0208007910a001e44180078f3e001e0b6800789de001e02980078996001e4128007800e01d60948075828a01d625c8075897601d63ab8075843601d65728075846e01d65c5807580f601d619f807592c601d65c1807580ea2422003c169000f0104003c883000f1e7c003c4ef000f001c03cc67300f3193c03cc07b00f32df403cc66f00f31b144d5400782d2001e03280079726001e02080078f52001e44280079106001e3cf800782da001e277800780a6001e2658007904a001e000800780f2001e046800795ca001e11b800795da001e554800782c2001e5c1800781da001e003817f896205fe5c5817f92c6241a0b0c4cb067d03b65c180ed95ee03b616280ed82d203b65c180ed908e03b642580ed8d4203b643380ed85c203b603d80ed971603b65f98778811b05a4046c041011b220c046c79f011b13bc046c053011b03b4046c8d1011b02340b0c21b02c301ec0b0c9ab0d8903b60b480ed808203b644180ed89de03b60bf80ed8b6203b64d780ed8d8a2d0a03cc06500f32e4c03cc04100f31ea403cc88500f3220c03cc79f00f305b403cc4ef00f3014c03cc82500f319bc03ccb7d00f301e4076c4af01db109c076c07501db0264076c19f01db2e0c076c04101db014c076c4c301db2e2c076c06501db2214076c7a701db1e74076c88301db1e7c076c16d01db13bc076c4cb01db086c076c07b01db03b40b0c5c702c30fd40b0c17702c3030c0b0c8c702c323b40b0c23302c321ec11c40ed82d203b642380ed963e1b2204cc1f5013307a44684075970601d6337807596fa01d633a80758cbe01d629180758dca01d603a8099960e026610d8099908e02660fa819080f319bc03ccb7d00f319d403cc65f00f3199403cc4cb00f308dc03cc52300f3026403cc42700f10266265809995da0266556809997020266572809987ee026611b80998da602660bb8099867e02660b080998c3202665c18099813203b61d380ed871e03b637280ed960e03b637e80ed83e6211a03ccb8300f3) (ReplayFast.packedGroup 6 0x4de363813788e204de2e18137800604de159813783a204de5c98137872204de144813785c204de24d8137831204de2e58137930a04de31d8b82813b131404ec12d013b05e404ec377013b0c6404ec3f5013b051404ec135013b1b7404ec17d013b2e2c04ec049013b05ec04ec887013b0c8c04ec137013b050c04ec149013b0ea404ec571013b02740a5c16502970b8c0a5cb9302972e0c495409d813a052e5ca814b946e052e536814b89d6052e045814b840e17f20a4c14b00c505161c7814588ea05160538536828700e40a1c027021504fe0bc813f863204fe1fa813f898a0bda09bc179026f0c6409bc887026f055409bc7ed00c504b60b4812d826a04b64d5812d8d8a04b6096813794da04de0bb8137863204de5b78b2a826b001c267413382d21b12098c4c50b2d03d612e80f4824b15b4092c3b5024b37bc092c3f307a1041e5c98107901e041e4478107800e041e0838125970624aa083c80f020f223c083c177020f2de4083c011020f05a4083c107024b0a04092c0c9024b0314092cb7d0301041e0048107820a041e407810782ee041e5bc810785ca041e5c98107955a041e16f8107833e041e5be81079356041e0b481078302041e0648107850e041e12e810782d2041e2ff810784d2041e15981078df2041e08781078d0627a2082c177020b2144082c85f020b2e0c082c4db172503e642880f9904a03e609980f9837e03e6001879481e30e84078cb8b01e30ea4078c0c901e303c407cc963062103c60b480f1971603c606480f1818a03c65be80f18c5603c609886c681b30bc4539408d904a07ba02bc9ab00af2e0402bcb9300af158402bc3f500af0bdc02bc52100af1034183400980c60026413800980ae0026004808d83fe02361f5808d8f520236163808d8dba0236447808d860a023606c808d811a03c656780f183f603c65c080f1972603c649980f191fa03c629880f18c420242046c063011b015c046c971011b2e2c046c827011b0024046c3eb011b1ea4046c2c7011b07fc046cb83011b0234078cb9301e307f4110408d81b20236413808d8dba023602b808d801202360ff808d811a03c61f580f18f5203c603180f192e203c65c580f1858e03c644780f1860a03c61fb80f1957e03c632580f181e203e60a180f9829203e60a380f9851603e6082835a81e303c407cc13f01f3063c0e340f1970603c607880f9844603e621580f9824a14ea078c16901e3067c078cb7d01e3198c0c040d980c6036604680d9904e036602b80d9801203660ff80d987d603663d480d992e203665c580d9858e036636e80d9911e036618280d981b203c65c180f1844203c60d080f183fa03c65c980f18c9603c65c180f18bda03c636980f18cb2108a06cc16901b3015c06cc79701b3259c06cc95b01b31b74483406389de0e12004c0070013015c004c3f700130b1c004c17700132744004c2450013018c004c2cb001329b4004c08d0013209c004406382d2018e02b8063858e018e4b3806392b6018e1fb8063904e018e36e806393a2018e1918063860a018e3cb80638d96018e51380639706018e53c806389b6018e5c080638d12018e5c98063955a018e475806385661e1a02bc16900af023402bc82700af1b7402bc14500af223c02bc30500af018c02bc00300af015c06ccb8301b32b3c06cc1fb01b32e0406cc0f101b3058406c40f180c603c636e80f1904e03c60a280f1814603c602b80f1970603c60fd80f1972603c656780f1970203c644780f194ae03c604680f1800603c618280f1820e03c629c80f18a6a03c628080f1897203c646880f181e203e607c8254820f018c083c6dd020f209c083c145020f015c083cb83020f07ec083cb93020f2b3c083cb81020f223c083ca57020f000c083c305020f234c083c925020f041c09ac9ad026b03240bf4091970202460488922820f05a4083c6dd020f209c083c145020f015c083cb83020f223c083c107026b26ac09ac5df026b20d4598405780c6015e36e8057904e015e0a280578146015e0ff8057911e015e0468057826a015e02b8137826e2e4a02bc14500af023402bc06300af000c02bc82700af1b7402bc88f00af0c1402bcabf00af192c02bcb8100af0a1c02bc24700af03e402bc1ab00af0ac402bc78900af015c0b6c1fb024d04de00181378f2e04de36e8137935604de0b4813780ca04de36281378c4a04de03d89fa826b05a409ac08d026b0d2409ac003026b0c1409ac6dd026b29b409ac387026b138409ac4eb026b0a2409ac641026b192c09acb81026b26ac09ac13705a9041e046810780c6041e00181078dba041e4138107828a041e4478107860a041e0ff810789de041e0838135970204d64288135957e04d63b78135970604d649781358b6204d64d78135972604d63cb813580ca04d616e8135834204d2083c063020f1b74083c827020f0514083c08d020f000c083c88f020f0c14083c101020f05b4083cb83020f091c083c251020f0a1c083c1c5020f041c0b7c8d102df0c940b7c56305ed05b6046816d80c605b6001816d828a05b6413816d8dba05b6447816d860a05b6080816d83f605b652b816d972605b608a816d91a2234a0b0c16902c32e4c0b0c4e102c313ac0b0c1b702c320d40b0c5df02c303240b0c19302c30c940b0c56902dd018e0b48063811a))))) (q (q (q (ReplayFast.packedGroup 6 0x7440334139832a04e60018139807e04e65be8139947604e60788139809e04e6412813996ca04e63258139873604e631581398ea60d7a07fc03f01ff2df407fc19501ff000c07fc0ff02730a0409cc0f10273097409cc8251101048621981218f12048621d8121887e2e52078c19501e30dac078c0c901e30314078cb7d01e318ac078c13701e3000c078c28901e32dbc078c18101e305e4078c0f102431aa45c5410783a2019a078c00902f9025e0bc80978dc2025a070c82501c3000c070c28101c30dac070c25d0fb501ce51a837e80d72dbc035c07300d7035c035cb8b00d5035e37080d782f2035e26180d78742035e54880d7935e035e3d481e680e71b84039c17900e72dbc039c00900e70fd4039c82500e719fc039c07301af2e2c06bc3a101af2a4406bc17d01af2a0406bc9af01af010c06bc1b103cd01ce5b7806b80d601ce0bc8073801201ce1fa8073904a01ce0018073814a01ce0848073821e01ce140807386d601ce00d807384ba01ce03180738fb601ce5ab8073947601ce090807396fa01ce5418073807a01ce154807390e601ce1118073843601ce0168073812a01ce4968073802a01ce1c7807381ae01ce5c9807380e6038625c849c81af0a6c06bc25d01af2ab406bc9cb01af2cb406bc0e101af148c06bcb9501af077c0d240a58192029606280a596fa029630485b480e714a4039c11f00e70e9c039c38f00e705e4039c00900e70fd4039c82500e7000c039c10900e70a04039c36b00e7003c039c25d00e7018c039c7db00e728d4039c6a900e7165c039c6ab00e704f4039c16b00e7160c039c8d100e70114039c43702b101ae370806b82f201ae004806b87ea01ae412806b833e01ae0c7806b832a01ae0d0806b96fa01ae090806b8c1201ae51a806b938a01ae3ae806b8e6201ae3cf806b90e601ae03580738b6a01ce44d80738d6a01ce03980a593ee029608f80a58752029608d848480e718ac039c30300e7229c245406b87ea01ae1cb806b90c201ae255806b915a01ae367806b834e01ae207806b91a201ae035807380e6029629480a58702029628280a59432029622080a5888a02963c480a581ae106204fc167013f209404fc88f013f1ea404fc3f5013f05dc04fc007013f26ac04fcb79013f000c04fc58f013f018c04fc93f013f14f404fcb81013f170c0834099898602661fc82f6811b26ac046c003011b234c046c825011b0fd4046c261011b132c046c4c3011b2e2c046c139011b04f4046c4b9011b14a4046c4af011b1584046c15b011b027c046c825011b2344046c153011b023404cc4c301332e2c04cc3f501330264052c7a9014b28ac052c0fd014b0e940ac409991a202662708099898602665c580998996026600180998a72026605280998d5202660788099833e0266327809986d6026625a809982b2026604c8a3882b7000c0adc00902b7234c0adc8d102b720940adc3f502b709840adc4cb02b7130c0adcb8b02b704e40adc13d02b713840adc4b902b714a40adc2f302b70bac0adcb5502b72c340adc53902b703540adc3a702b705ac354413d8f3e04f637f813d81fa1a8a09cc0030273234c09cc4b9027314a409cc8d1027312bc09cc4c30273132c09cc8250273158409cc139027b1ea409ec11f027b06dc09ec9ab027b066c09ec153027b027c09ec13d02b705e40adc45f02b718d4263409f813e2e0a09ec9ab027b0ea409ec79d027b2e2c09ec0a5027b002409ec3f5027b000c09ec0f1027b043c09ec281027b0a1c09ec29b027b068c09ec19f027b097409ec251027b089c09ecb7d027b04f40adc43700ad04e6001813991a604e6412813981fa04e633f813989a204e60d1813992f204e61cd81398c8204e60ad8138833700240cdc3f50337000c0cdc1ad033712e40cdc529033720940cdc4cb03370bcc0cdc2eb03370be40cdcb550337184c0cdc89103372c340cdc11f03372e0c0cdc19b03771e740ddc0f10377043c0ddc28f050d06de00181b7835a06de41281b7898606de5c581b7897206de26581b78ac206de00481b789de06de00381b791b206de32281b78a5206de46881b78b2206de2d881b7935e06de1fa81b7883606de58981b78c9206de05281b78bae06de17981b785f206de5aa81b7912206de58681b7823e06de5c181b7821e06de3ce80f0835b000c46941ab970206ae55a87fa823f14e408fc11f0a6d069e1cb84de834b2e0c0d2c6a104d506765c2819d8f3e10120cbc9f3032f09940d2416985d20e2a088c1690221064e0b4823e831305a40c4419182d207020c0c169030105460b4815080c305a4030418d85d209e2017c2e9005d060e174898282ff0ba41e5416f82d22b520b6c16915c105960b4856a82c305a44e1415582d21f120a5c2e906cd05260b48866828b05a42ff413f82d2177a09bc1690add04d60b486c6825b05a4366409d82d21b2203ac1690d89013e267804f809e01d6064807580ea0e4a027c04f013b04d404ec4cf01b90046001801180220a22043c83d1661013e0ca804f82d2013e4d5804f898a013e096804f82f2013e1bb804f863e013e18c804f8646013e412804f910e013e36e804f82fa013e5c5804f827e013e236804f813a013e043804f83b6013e5be804f8d52013e0278137961604de3158137913604de15281378e1204de38f81378e8e) (ReplayFast.packedGroup 6 0xc14027c3f5009f013c032cb8100cb0194033cb8300cf215c033ca5700cf0bdc033c11500cf2344033c25306d50196128836a809f0134027c1a3009f0104027c305009f000c027c851009f217c027c76f009f2e0c027c36b009f13bc027404d809a01965be806580ca019e0338069830201a62778069808201a61828069800601a60648069947601a63378069850e01a60c780698c9601a65c980698c4a01a64fb8069904201a608f806986f201a622a85b080cf0194033c04100cf003c033c3f500cf2094033c17900cf21cc033c67f00cf13bc033c07300cf2e2c27e4065809a01965be8065808201961828065818601960078065904a01963d4806583620196304806580aa01965c5806582f201963708065874213a202ac82500ab2dbc202404d809a01565c5805580aa019627785f080ab031402ac00f00ab0fd402ac82500ab06c402ac06f00a901360268055818a01560208055860a01560618055904a01560018055833e01561b580558c9601565c9805596de0156202805589de01563ab8055812a015604680559702015642880558ede01565c1804f8b62013e12d81b8809b0104026c00f009b0fd4026c825009b05e4026c87300e501064128041808201363d4804d800e0136277804d96de01362f8804d911e01365c5804d809a013e0278055963a015602a8065833e0196062806581c201961b580658d5601964a2806580d62e0202ac17900ab0fd402ac6a300ab000c02ac6a900ab16d402ac0c900ab1aac02ac28700ab251402ac06b1701013e026804f8082013e3d4804f89de013e003804f904a013e5b7804f911e013e0bc804f87ea013e370804f90ca013e5a1804f8be2013e5c5804f8d46013e001804f809e01565be80558d5201562da80559136015606480558d6a01561b9805591e60156143805587520156546805580fe01e2027c04d009f0104027c79f009f1ea4027c4ef009f001c027c825009f2dbc027c88f009f05e4027c3f5009f1b84027c865009f2d0c027c5f1009f2e2c027c009009f000c027c19f009f0314027c055009f1864027c64f009f0384027c21b009f0dac027c6ab009f1ad4027c675009f1f34027c06d009f01fc027c095009f24b4027c3a9009f0e3c027c8f3009f05ac027c899009f013c032c38d00cb2cdc032c9850371013e5c1804f8a4a013e2d0804f81d6013e12b85b0809b0104026c79f009b001c026c825009b1ea4026cb6f009b223c026c179009b0fd4026c6e1009b13bc026c5f1009b2e2c026c009009b000c026c1a3009b1d5c026c21b009b00b4026c04d009f0bdc027c4af009f12e4027c0db009f10ac027c1e1009f013c032c0c500cb0154032c61900cb01b4032c10900cb0dac032c7c900cb006c032c01500cb01fc032c09500cb14bc032cb7100cb0214032c15911a1013e5c1804f8346013e5be804f8d52013e38f804f8486013e1ba804f9086013e1a0804f95fe0442026c041009b1d0c026c1a3009b001c026c825009b1ea4026cb6f009b223c026c179009b0fd4026c6e1009b13bc026c5f1009b2e2c026c003009b11b4026c04d009f1aa4027c51d009f090c027c289009f0e44027c0cb009f2004027cb83009f02840b9404d88da0136020804d8e8601360d1804d800e0136412804d96de0136447804d82f20136004804d87ea0136062804d80aa013630c804d86d601363e4804d85322002020c82500830104026cb6f112100fe0398b8a801f26ac007cb6f001f003c01fc0f1007f065401fc04f007f209401fc03f009b0134032c17900cb223c032c19d00cb0194033ca6d16550196325806597260196412806581fa019610c806596aa01960bc80658012019612e806587ea0196001806580ca019e42a80678446019e13a806780ea019e04e806782c2019e04a806781ba019e189806784fe019e18380678642019e08680678cea019e496806784ce019e0f180678916019e18d806784c2019e22f8067837a0b62026c003009b2dbc026c009009b26ac026c00f009b03c4026c25d009b0654026c3f5009b2094026c463009b042c026c109009b2df4026c0c9009b032c026c62b009b1314026c137009b04d4026c58f009b2a04026c46d009b0a64026c069009b0014026cb81009b0ea4026c1db009b2494026c3a1009b1cf4026cb8b009b281c026c7fd009b072c170403f800600fe5b7803f801200fe007803f87ea00fe277803f807e0136231804d821201365be804d81920136065804d898a013617d804d8b1e0136034804d8232013620885b0807f13bc01fc9ab007f000c01fcb6f007f03c401fc195007f013c01fc825007f05e401fc0fd007f223c01fc19d007f066401fc855007f192c01fc223007f086c01fc075007f2e4c01fc095007f1ea401fc92d007f04c401fc8fd007f0ea401fc759025d003e01f800f96fa003e078800f84ba003e412800f9102003e001800f801e01365b7804d801201360bd804d827201365c9804d81fe01360ca804d809e01361fa804d904a01364e3804d93b60136065804d812e028a007c139001f2e4c007c0ff001f0654007c003001f00fc007cb7d001f28ec007c04d001f2e2c007c043001f0fd4007c62b001f226c007c8ef001f003c033c13700cf11c4033c9c700cf02d4033c0cb00cf040c033c64900cf0ea4033c47900cf26bc033c13500cf)) (q (ReplayFast.packedGroup 6 0xe3ce80038006003e007805780c6015e02180578e92015e2f88057821a015e5c580578c12015e5be8057833e015e327805786d6015e10d8057812a015e496805784ba015e325805780f6015e09480579356015e189805788be015e5c98057860e015e1908057813a015e561805780ca015e0f1805784ce015e3fe80578d06148a001c03f000705dc001c17900072094001cb6f0007223c001cb550007028c001c0110007000c02bc28100af0a1c02bc08f00af068402bc64b00af2e4c02bc06700af27dc02bcb8100af047c02bc85100af117c02bc3151705003e001800f807e003e0bc800f904a003e0bb800f8146003e5b7800f80ae003e447800f80c6003e2f8800f9716003e0078069833e1aa2007c5f1001f2e2c007c011001f0104007c36b001f192c007cb93001f003c034c9ab0641015e533805780c603b201fcb6f007f010401fc9ab007f00fc02bc98900ad00fe01f806996fa01a6004806980ee01a65c58069802201a61fa8069821201a60218069935601a65c9806980ae01a60cf8069802201a60208069800601a6140806986d601a60318069864201a60078069932e01a6032806981f22e02032c2530119003e412800f801e019651a806587ea01960018065802201961408065827a01961b580658ec201961118065812a019631f8065811a270202bc03f00af2df402bc00900af01dc02bcb8b00af28d402bc01100af0fd402bc10900af010c02bc19f00af010402bc9ab00af003c02bc82500af000c02bcb8300af0a0402bc4b500af0dac02bc13d00af2e0402bc25900af018c02bcb2b00af0c8402bc05700cb1d84032c7310235015e4cb80578686015e0cb80578856015e0228aae807f004401fc00f007f209401fc003007f26c401fc03f00af0c740d8403f802200fe4d8803f808200fe4d5803f807e015e33780578ce2015e32e805780ae01965c5806580ca01a65c1806980d201ae5c9806b96be251a034c01100d30fd4034c66300d3043c034c9ab00d32dbc034cb8300d319bc034c04100d304ec034c06700d32e04034cb8300d30044034c04100d32094034c00300d32144034c0f500d31dd4034c95100d31a0c034c1ab00d3122c13f40678022019e001806784aa0232032ca3500cb226c032c66f00cb18ac032c01100cb0104032c00f00cb2094032c00300cb0a04032c1a300cb067c032c9c500cb2dbc032c28700cb17bc032c20f00cb0944032cb8100cb046c59540578132015e1d080578986015e29b805796de015e02b8065970601961a488fe80af11b402bc4c300af295c02bc09f00af1b8402bc30100af170402bcb9300af2124068403f802200fe4d8803f935600fe0c0803f8c5600fe008803f800600fe01f8057863a015e070805780ae01960478065913601965c58065813201961d08065898623fa02bc01100af038402bc19f0bd100fe5b7803f802200fe020803f801e00fe412803f800600fe1b5803f850e00fe0d1803f833e00fe440803f8d5200fe13f803f864200fe5c5803f857e035a008c0c900230314008cb7d0023004401fc1a3007f00fc02bcb6f00af060402bc0d700af2e2c02bc6090b69013e049818a807f004401fc1a3007f003c01fc3f5007f209401fc003007f2dbc01fc0fd007f019401fc825007f004401fcb6f007f03f401fc1a3007f032c01fc0b5007f0fd401fc003007f101401fc39b007f1b8401fc67f007f00fc027c58f009f112c04040118022013e5b7804f809e015e062805796fa015e06480578302015e052805781ae2e2a008c04f0023032c008c00f00230fd4008c8250023000c008c01100af2dbc02bc0fd00af015c032c0bb00cb0c14032c16700cb1b84032c67f00cb00fc032c58f00cb033c032c07300cb1e24032cb8b00cb045c3454057904a015e07e80578006015e1cd8057880a015e19b80578dc200fe007803f87ea00fe412803f860200fa008c01100af2dbc02bc0cb00af031402bc0b500af010402bc82500af03f402bc39b00af101402bc9ab00af1b8402bc30700af1aa402bc08100af0c045c54011904a0046062801196fa0046440801184ea00460648011808200464d580118176004605f80118c5600460088057910e015e09a8057810e2e0a027c0c5009f2df4027c04f00af000c02bc71900af090c02bc71f00af1c2402bc9ab00af015c032c32900cb082c032cb6f00cb000c032c04100cb1904032c8d900cb2e0c032c08d00cb2e4c4a3405796de015e0208320809f000c027c0c5009f2df4027c719009f0a24027c0cb009f02d4027c305009f0cdc027c64b009f02ec027cb93009f0134027c055009f21dc027c097009f18ac027c3f5009f1b84027c179009f11d4027c3a9009f09c4027c9af009f003c027cc0b009f1c24027c041009f2094027c301009f2e2c027c89b009f1214027c5bf009f2d8c027c893009f1d7c027c73b00ad0136062804d96fa0136064804d90e60602020c00300830104026c04d009f068c027c04f00cb1e7c032c87300cb13bc032ca6700cb086c0a8404f809a013e0d1804f8082013e182804f8186013e1fa804f8006013e0278065818a0196065806596fa019638c806580aa01961448065866e01960bc80658dc20196325806588ea019623c806586f201965c9806588220196290806587061e22027c04d009f068c027c041009f) (q (ReplayFast.packedGroup 6 0x5e405c404f84da013a048c4ef01231d5c048ca37012302440a640978dba025e0bc80979702025e17880978dc2025e43280978c56025e0018097904a025e02480979112025e4c68097862e025e30c809780da025e5c580978d52025e11e80978346025e04b809984e2026623a8099935e02661d4809980f2261a04bc305012f174c04bc273066d01b65c0806d8dc201b636e806d82f201b6548806d874201b603684748127132c049ca31012728d4049cb8b012713bc27e406d8b4e01b2027c1a1009f063c027c1a3009f1b84027c4ef009f24dc027c179009f0a1c027c0c9009f18ac027c23d009f2e2c027ca91009f0e84027c12b009f26bc027c4e9009f03ec027c135009f2c8c027c8a5009f1964027408f935e05b2046c3c9024902265c080898586022606c8089840202261a58268810b2dbc5954071935e01c620880718126095a020c04100e3001c0424041810e0106407804180e2010642f804190a201063b78040810f203c043c167010f0414202404182f201060438041972601060bc8041901e0106161804184760106020808980fa11ca020c0090083106c020c0410113043c044c45301130d8c56040879726021e18280878012021e0018087901e021e1d080879716021e4c3808788da021e0de8087944a021e127808788aa021e22d8087887a021e28f80878f12021e08780878b62021e2a98040810b2e14042c80f0735020e409879481030324040c0c5010308f4040c8ef01032df4040c71f0103226c15b4079971601e63518079821e01e630c8079819201e611e807996fa01e647780798e3e01e644d80798b7e01e6106832880d314e4034c93300d31304034ca8100d3144c034c9f700d3040c034402d81aa00b603b802d874200b6169802d96fa00b6499802d8a2600b64fb802d844200b6315802d843600b65c1802d805a01e603c80818dc2059203cc47500f32a0403cc4470e0501c6370807186c201c6082816680db0bc4040406b899601ae518806b924a2922017c003005f2dbc017cb31005f2094017caed005f2cf4017c02f00d705e4035c177111d00be801802f800600be7fc802f96de00be598802f904a00be576802f967e00be177802f87fa00be4a3802f970600be556802f970200be004802f939e00be59d802f9f2a00be59c802f9fb600be729802f967a00be554802f95ca00be11b802f9cf600be595802f864200be13e802f9a2200be035802f96fa00be036802f92a200be304802f981600be091802f86ba00be03a802f815600be7d0802f806200be758802f962200be448802f855600be7f1802f8eb200be3a4802f9bde00be494802f86b200be6de802f9b4e00be01780719c7201c2035c82500d72dbc035c00900d701dc035cb8b00d70b84035c19100d701ac16d406d95ca01b611b806d96fa01b6036807992a204d2038cb6300e32204038c1910bd501b65be806d92a201b6153806d908201b6384806d8bd201b62f9806d845e2532035c99700d7148c3ed405f8a72017e0bc805f8012017e5c9805f8476017e223805f93ee017e087805f8436017e00d805f80be02da034c10f00d3086c034c01b00d300b4034c05f130101961d08065871214d2029c4f300a71b84029c39700a72dbc029c17900a7107c029c86500a72a44029c22500a7141c029cb8b00a70474029ca3500a716c4029c82506e1012605580498166012608c80498822012604084788087000c021c04300930fdc029404389de010e0ca80438006010e48280439716010e003804380a6010e0bc80438dba010e02480438dce010e10d8043805a010e196804396de010e03480438086019601c80658286019611e806580ca01ae0ed806b8ea601ae5c0806b850601ae17a8b8280871b74021c0670087255c021c179008501a636e806980ce01a64ab806982f201a61a280698072010a033c3f700cf05e4033c0b500cf276c033c0c700cf0004033c07f0519010e37380438436010e0168043865a010e1fb804388c6010e5be804390ca010e44d80438c56010e02480438006010e4b180438086019e5c08067836a019e5c9806781aa019e2aa80679302019e5ca806788f2019e23a8067935e019e20d80678752019e47d8067862e019e06f8067821e019e54580678192019e0c4806784c60222021c3f700870124021c04300cf1304033c47300cf048412b40438092010e03280438086019e231806796fa019e43280679136019e31580678752019e1c780678dfa019e08780678192019e090806791de019e238806788f2019e4d78067820e0222032c10b00cb020c540405780061c8202ac6e100ab05e402ac00300ab21f402ac29f00ab015c02ac00900ab2a4402acb8b00ab2e0c02ac23700ab1b9402acaed00ab2ab402acb8100ab120402ac87300ab018c02ac55300ab26ac02acb4300ab2e0c02ac05500cb04d4032c00500cb0b84032caf70351015e5c1805790fa015e001805795da015e55680579702015e14f805782f2015e004805780c6015e4d780578822015e20d8055931a01565a18092801f26540074041860a01064448041970201063b7804185ae01c201fc38f02bd00464478011905a04b2007caff1661000e0208003807e000e0bc8003904a000e0bb80038146000e008800387ea000e5b7800380aa000e004800396aa000e0ce8003911e) (ReplayFast.packedGroup 6 0x1ea4008c82500230d94008ca6f002313bc008c01100872df4021c19f00870314021c64f008726ac021c21b0087110c021c0950087015c021c07b0087192c021c1330087073c021cb93008719d4021c3cd00872e2c021c9870087255c021c46d0087010c029c6e500a72e0c029c2c900a70e34029c455158100464128011800600465b78011800e004653780118cde0046440801184ba004602980118c5600461468011825a0046008806d845a01b6025806d868201b63f0806d82922baa029c82500a72204029c25d00a719bc029cb6f00a7001c029ca6f00a713bc029c13f00a720b4029c05300db023c2d8403d904a00f65b7803d801200f6001803d82f200f6370803d802e00f65be803d833e00f6062803d80ee00f6140803d971600f6564803d930e00f603e803d80ce00f6063803d868a00f6236803d81b600f61548015807a005600d8015833e005606280158886005627780158436005600a806d942601b648e806d859a01b6125806d862e01b64e5806d871e01b6069806d81be01b65c9806d82d601b605b85cc80af051402bc09d00af2df402bc07b00af067c02bc4ef0435014e0018053833e014e5be8053802e014e412805396de014e0d08053831e014e1828053838a014e19280538ede014e40e80539702014e0ab80539112014e0298057867a015e14380578cde015e09f8057833e015e5be80579102015e277805783ae015e02b806d863601b6124816c80af23f411b405381d2014e1828053833e014e5be8053802e014e0658053845a014e07b805381e6014e0fc8053828a014e4d78053934211e2025c0030097110c025c0c900970314025cb7d0097005c025c62b009704b4025c0cb00972e0c025c00700972e04025c825009729bc025c36500970c14025c22d00970d04025c0af009703a4025c157009713bc025c42b00971544025c64100972204025c14916d5010e004804380a6010e20880438836010e021804b88b2012e22b804b88a6012e21e804b8c92012e06c804b8f12012e5c0804b821e012e020804b80fe012e3cf804b8f52012e221804b8342012e4fb804b8426012e27787788087001c021c8250087010c025c7a9009703f4025c361009701f423a40438006010e02980438836010e0048043904a010e02b80438086012e07e804b809e012e020804b860a0222021c057008713bc021c0030087014c021c411008726bc021c82500871e7c021cb43008723f4021c539008714d4021c933008727dc021c04b008705e4021c23b008711d4021c3f70087010c3e1404b93ee012e003804b8006012e447804b8266012e05f804b860a012e221804b8c96012e025806d957601b633a806d95da01b611b806d88da01b60b7806d8eda102202bc4ef00af001c02bc82500ad014e0038053904a014e036805380a601be277806f844a015e3708057833a015e5a1805791fa015e29c80578a6a015e4998057826e015e4fb80578192015e221805780ae01be243804a80db001c036c82500db1ea4036c0fd00db0d84036c07d08e5014e277805380a601b62a9806d8b6201b62dc853880a713bc029c43500a710f4029c78900a70c5c029c53900a716e4029c9f700a716c4029c44300a7097c298404f9122013e0188894809702540a6404390362b9200bc6e1002f1b7400bc6df002f1b5400bc179002f209400bc043002f02b400bc41b002f0fa400bc0cb002f284c00bc553002f01bc00bc109002f0c7400bc0170097014c025ca91009711cc025cb8b009726ac025c3a900972494025c62b009722ac025c5b500971aa4025c8fb009722ec025c5ef009728ec025c9c700970874025c18700970614025c9c50097085c0394043904a010e00380438dc2010e0bc80438086012e5bb804b8f52012e586804b8082012e03e804b80da012e432804b82e22e2a021c0990087010c025c873009701f4025c041012d010e00180438132010e370804389de010e0498043904a010e003804382f2010e15580438086012e04f804b90ca012e025804f9726013e2aa804f914e013e4d5804e80bf1b8402fc6dd00bf05e402fca8100bf017c23a404f8c56013e412804f8dc2013e36e804f82f2013e572804f846e013e576804f805a013e5c5804f8d46013e44d804f80d2013e1d4804f841a013e03c804f8b7e013e444804f8f222e02025c09f0097000c025c0990097024c025c82500971b74025c1790097012c027c2f1009f2e043cd404b8dc2012e0bc804b813e012e432804b9356012e315804b800e012e412804b8006012e04c804b9122012e3ce804b8126012e36e804b8dbe012e36a804b95ca012e11b804b95da012e236804b955a012e554804b9702012e025804f9716013e351804f9136013e4b1804f809e01c61d48071811601c60408071917601c647d807196c601c64c68071843a01c638480718bb201c6002807192a217d2027c6e1009f1b74027c179009f11cc027ca81009f16b4027c257009f01c4027cba5009f08f4027cb83009f1aa4027c1a30c81012e5c0804b813e012e412804b800e012e04c804b8556012e370804b9122012e277804b8dba012e0bc804b9522012e1d0804b8256012e169804b89fa012e25d804b868e012e547804b8b5a012e12b804b88ea012e18b804b814e012e025804f887e013e048804f84f6013a04fc07d0133)))) (q (q (ReplayFast.packedGroup 6 0xc002c80f000b001c002c01d000b006c002c021000b007c002c037000b3ba4002cda5000b2df4002c00d000b1e24002c005002d0036003800d9716003651a800d82ba0036407800d842a0036004800d80460036299800d930e00361fb800d818e0036087800d801a00960bb80258fe63942011c0010047203c011cb83004714cc011c62b0047003c011c0c702a90076407801d800e00765c5801d803a008e0118025868a009651a853280470024011c00700472e2c011c3a30047038c011c027004700a4011ce5100473694011ca3500473ba4011c00d00472e0c011c965004705dc19d400d80120036688800d802a00361df800d82fe00361ab800d810e00363cf800d9bde003627c800d9b5e0036003800d971600360ae800d80020036407800d842a003614b800d80a200360b4800d9bca00362ce800d9c960036397800d8e8200361eb800da00600367fc800d80220036780800d80ba003602c800d806a003602d800d925200366ef800d8ada0036390800d836a00364c3800d867e0036723800d9f4200365c9800d86560036758800d911e0036567800d8e7e00362a3800d87fa00363a2800d8fc2003673d800d879e00361e2800d902200363f1800d8fba0036066800d867200361f6800d869a00361de800d8e6e0036720800d9c86003671c800d87660036440800d801a052a00ec789003b001400ec0c5003b203c00ec007002f2e2c00bcb7d002f226c00bc62b002f26ac00bca35002f085400bc60903250046000801196ee222a003c3f1000f001c008cb6f0011001e0038011903600460018011800200465b780118022005e1a380179146005e5c0801796fa005e04180179102005e3d780179356005e5b18084802b33dc00ac0e719f100460bc8011802a00460bb8011807600460038011809600461b28011852200464b28011972600465c1801193560046031801182da004600880178192005e0868017804a005e5be801785a6005e32780178a12005e379801783ca005e2138017803a005e0a383cc802b05e400ac03b002b017400ac047002b00d400ac05b002b2e0400ac6fd002b043400ac0c90021001e5b780078012001e01d8007800e0056008801582f200563708015874200561f88a8080232dbc008c009002326ac008c181002301d4008cb7d002301ec008c19f00230314008c023002300941d14007904a001e5b780078012001e01d80078192001e0088007800e00561b7888e802305e4008c3f10211001e003801181920046412801196de004600480118076004600080119356004613f80118ae2004606e80118626004604280118642004600a801194da0046032801187ee0046086801181c600460738011970200464288011891600465c180118ffa004655a80118022005e5be8017833e005e1d0822080230514008c26712a1001e412800796de001e01d80078002001e4d580078006001e12e80078022001e5be8007800e005e31580178192005e1898017810a005e1838017802a005e0a28017802e00fe06e803f94da00fe41e803f84ce00fe182803f80ca00fe5c1803f92a200fe30b803f87ee00fe1a0803f846e00fe28b803f850e00fe06089b8802f000400bc9ab002f021400bc017007f01ac01740179726005e412801796de005e0018017809e005e3d4801780c6005e145801793ee0b4a00ac009002b05e419d401184ba24da003cb6f000f0024003c03b000f2df4003c62b000f0604003c35d000f05e4003c3a1000f0fc4540400196de00060038001800200460258011802200562a980158aa200565378015860a005600a8017831e005e0cf801784de005e5be8017802e00fe168803f90ae00fe5c0803f970600fe0e2803f864a00fe0ab803f911200fe071803f81d200fe093803f903a00fe0f5803f83be00fe05e803f828a00fe4cf803f80fa00fe07d803f807e012200bc001002f001c00bca6f002f0c1400bc003002f209400bc011002f154c00bc551002d00560008015800e00565378015860a00560018015904a005600880158aa600562a88015802a005e277801791fa005e576801788da005e5b48017849e005e4b280179702005e444809a802b001c00ac2d1002b215c0214001904a000600880018aa600060008015800e0056001801582f2005637080158dba005600b8015812600565be8015833e0056062801580ee005649b8015971600565b780158f8600561b8801595da0056020801580ce00560638015868a00564b1801588da00563cf8015802a0136208804d8aaa0136138804d97260136120805480832094020c5530083000c020c37100832bb4020c041009b0e6c026c46d009b2e04026c305009b192c026c24f1319012e5bb83d280872e04021cb8300870944025403d94760602008c03d0023000c008cb6f00232094008c4ef0023001c008ca6f0023246c008c30500231ea4008c01100870404021c78d00872df4021c043009b0684026c04d00a70a1c029c64b00a70604029cb9300a719c4029c65d00a7303c029c9f700a714e4029cb7f00a714f4029c64d00a70ea4029cb8b00a7053c029c60900a71bec029c05300af165402bc0611705014e22a85b0809b1e34026cb7d009b03240c040438022010e5b78043800e010e48d804394de010e02682808023000c008cb6f0023001c008c91b0023) (ReplayFast.packedGroup 5 0x1e5c5800795da001e4b480078222001e236800780d2001e5be8007874e001e0b580078812001e2068007888e02da002cb6f000b0024002cd11000b0054002c3bf000b05fc002c005000f2e04003c29d000f00ac003cdaf000f011c003c05b000f00d4003c05d000f1bf4003ce53000f0044003c00700173c04005cb8b00170034005ce390017000c005c0010017004c005cff90017400c005c825001728d4005c017001700e4005c02100170064005c01f001700dc005cdbd00173ba4005c3af00170634005cdc500170da4005cde50017060c005c3b900170edc005ce4900173914005c74100171cfc005c3d700170f3c005c00b0037204400dc01b003b094400ec25d003b2e0c00ece79003b023400ec3c5003b390400ec351003b1cdc00ec3bd003b0d3c00ecef5003b3c2c00ec023003b2e4c00ec025003b3e8400ec547003900965c080258dc200964b480258c26009610282ac80472e0c011c2bb004710dc011caf700470a4c372401d97260076193801d84ee00761a6801d9d62007617581528037209400dc00300370abc00dc46d130d005e00380179716005e51a8017904a005e00480178006005e023801780b6005e01a801780ba005e00280179702005e37e8017802e006e0d1801b832a006e0cf801b96fa006e304801b8ec2006e0e1801b80360076136801d856a0076157801d96aa0076236801d86fa042a00dc0090037044c00dc10d00372d5400dc3f7003712dc15640178012005e00280179702005e023801780b6005e01a801780ba005e37e80178746005e0068017800e005e5c58017808e005e02d8017806a005e02e8017800a005e5c080178dfa005e00b801b8036007600e8023818a008e139802396fa00f200ec009003b05e400ec10b00f9006e004801b946a006e412801b8562006e5aa801b8216006e1b88288802f209400bc003002f11b44c3400d800e00365c5800d801a005e023801780b6005e01a801780ba005e00280179702005e37e8017802e006e01b86a8802f206c00bc009002f005c00dcb550037042c00dc3f70037000c56440179036005e156801788da005e0018986801b0014006cb81001b011c006c05b001b00d4006c05d001b1bf4006c007001b2e2c006c059001b007c006c1b3001b070c006c81b001b28d4006c00d002f2df400bc009002f03141d1400d8c122722002c007000b2e2c002c003000b06d4002c005001b02a4006cb93001b02c4006c649001b0024006c3df001b0004006c0e5001b203c006c00d002f11b400bc3d9002f008400bc10b002f2d5400bc409002f1684189400d80060036003800d971600364078986800b)) (q (ReplayFast.packedGroup 4 0x4e02f8013874e02da008c00d002308dc008cae5002305e4007c063001f26ac007c313001f2d0c007c09d001f0584007c21f00e90036031800d89960036518800d924a14d2005c9210017001c005cb83001705dc005c32300170b94005cb9300170504005cb810017002c006c3a1001b2e2c006c0030369002e2b8800b800e002e5c1800b9116002e031800b9356002e369800b8a6a002e45a800b80f6002e005800d80ea003600180308017018c005c88b001714d4005c4cb00172094005c00700172e0c005c17700170c8c005c2e500172e4c005c27d00170034005cb7d0017002c4a8400d800e00365c1800d8ae20036445800d80c60036369800d8a6a003645a800d89960036412800d8c9e00365d5800d83ca0036022833e8017000c11b40098012133a003c00b000f001c006c179001b15c4006c063001b133c006c005001b05dc006c0fd001b06bc006c175001b058c006c965001b0734006c0a3001b2e04006cb93001b02dc006c8fd001b14e4006c621001b117c48a400b904a2482003c4cf000f000c003c063000f001c005c2370017132c005ca310017249429a40078ae2001e0318007801e001e267800780fa001e00280078012001e00180079356001e44580079256001e18380079726001e016800781aa001e47e8007839e) (q (ReplayFast.packedGroup 3 0xe0058003800a000e0018b84800b002c002cb85000b2094002c88b000b26ac002c321000b09fc002c011000b0034002c237000b0024002cab9000b001c002cb83000b15c4002c00b000b2e14002c005001f018c007c00f00270c14009c88f00272d0c009c6e1002700bc009cb93002700b4009c2f900270bf4009c2ff00272e2c009cb8100270354009c0ef00271a8c009c48b002700cc009c9c5146d003e445800f9356003e183800f801a003e576800f88da003e11b800f95ca003e55c800f8ae2003e005800f970a003e002800f80c6003e5a1800f801e004e01780139726004e2048013888e004e21a8013881a) (ReplayFast.packedGroup 0 0x129200065b780018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2210000000002000100002002000000100020002000000001121200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2210000000002000100002002000000100020002000000001121200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2210000000002000100002002000000100020002000000001121200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 53, 56, 60, 97, 113, 128, 157, 169, 188, 205, 244, 249, 253] 0x2210000000002000100002002000000100020002000000001121200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
