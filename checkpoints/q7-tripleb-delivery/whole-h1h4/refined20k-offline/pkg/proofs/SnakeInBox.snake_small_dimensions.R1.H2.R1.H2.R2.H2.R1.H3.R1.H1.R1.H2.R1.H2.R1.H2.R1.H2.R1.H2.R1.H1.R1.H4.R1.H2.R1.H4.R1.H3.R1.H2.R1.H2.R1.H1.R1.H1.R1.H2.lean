import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a324628c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ca31452865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1da1b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c629451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x11718f) (leaf 0x133836))) (.fork (.fork (leaf 0x101153) (leaf 0xda19426845)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53837) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x112a23)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1b432825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3544a855)) (.fork (leaf 0x2022043e871) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc59833) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x10f1a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2344580d) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b899) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10f1fb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x10d197) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb355f2bc)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x5d03a)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c658c7)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19626c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1be36c6b8d3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d452835) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1d439833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844e891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1822e45a899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622b454831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11b806)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e42c839) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4e01c)) (.fork (leaf 0x1762d4598a3) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be3446784f)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1be27c4d81f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1de39c678c7)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x20220438841) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x18620c21803)) (.fork (leaf 0x1722d452835) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb5563234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x10e1c5)) (.fork (leaf 0xea1b432825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043f879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6588f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5589b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da334658c5)) (.fork (leaf 0x1d21c434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc2a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb155b2b4)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0xee1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4b81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc29833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1722a453889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43582d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be36c6585b)) (.fork (leaf 0x11018f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e478881)) (.fork (leaf 0x1622b448831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39452865)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb956b236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f859) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b62744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba35469855)) (.fork (leaf 0x1021e434859) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7)) (.fork (leaf 0x16e2d459893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1ac2682d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e638c59873)) (.fork (leaf 0x1c629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6585b)) (.fork (leaf 0x14224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33847) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4d897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023846f8a1)) (.fork (leaf 0x117195) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1da394668c5)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea35462855)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x101147) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1171a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a626c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da374688cd)) (.fork (leaf 0xde1b43584b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x114a27)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d42a835) (leaf 0x12a824))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ca38c52865)) (.fork (leaf 0x114197) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb4561234)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa33462845)) (.fork (leaf 0xd219422825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235462895)) (.fork (leaf 0x1021fc3785f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x102145) (leaf 0x79072)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc32835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622b45588d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3cc728e3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b232463889)) (.fork (leaf 0xee1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124898))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63746d85b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d454839) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12b826))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c456831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239452865)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb8569236)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5702e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec5589b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c234467851)) (.fork (leaf 0xfa1d439865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1b235c6a8d3)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae33c63847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2d452895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021c436831) (leaf 0x12789e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f22e45b839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb6565234)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda19422825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043f861) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xde19c2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1181ed)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x131832))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1da2b45282d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1181e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1a433847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23a473869)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b897)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722dc53837) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1141f5)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be344678cb)) (.fork (leaf 0xda1ac3284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc71873)) (.fork (leaf 0x1101a1) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x11318f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43b869) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c460881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xba56d236)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x12c828))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e638c69873)) (.fork (leaf 0x15629c51883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215429845) (leaf 0xea1942a845)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23a473869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x116a2b)) (.fork (leaf 0x10e195) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea35462895)) (.fork (leaf 0x2022043e841) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be33c6384f)) (.fork (leaf 0x10416f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1131a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b839) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x110197) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11a804)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10f1ab) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1d239c728e3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61d439853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f636c5d89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x124818))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822c456891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb7d68236)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca31461845)) (.fork (leaf 0xea1b434865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x102a03) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5602c)) (.fork (leaf 0x1762d459893) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2ec5983b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1101e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10213d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1a233c668cb)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021c436869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da374668c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc4c839) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a472865)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1181c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3646a855)) (.fork (leaf 0x2022043f871) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc59833) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0x13625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc5583b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234466851)) (.fork (leaf 0xf21d432855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2c45682d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c69897)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2e45b897) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x10f1f5)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b435865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc718d3)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x11218f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2f45d89b) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b875) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c456831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb9d6c236)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19a31461845)) (.fork (leaf 0x1021842f821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e434839) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x87)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e634c59873)) (.fork (leaf 0x1c62ac51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215429815) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5683d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1aa3144a855)) (.fork (leaf 0x2022043c841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x104147) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac2582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc214427849) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc54839) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1942a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb4d62234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xea1b432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235462855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x103145) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc59893) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de37c678cb)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2444688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234466851)) (.fork (leaf 0x1ea1d439865) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622b45582d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc59897) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10d18f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc33837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a236)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43685d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5b036)) (.fork (leaf 0x1762d459833) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be33c658c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e234467851)) (.fork (leaf 0xfa1d439855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762b45582b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c63847)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x16a2944a835) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1422744c821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422644a889) (leaf 0x139842))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb6d66234)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x2022043f841) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc59893) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1941a825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d42a835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da39471865)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1a433827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1181f5)) (.fork (leaf 0x1722a452889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be344678c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b634c6585b)) (.fork (leaf 0x11518f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5589b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238460881)) (.fork (leaf 0x10e1b1) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea39452865)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbbd702de)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dc40a78f72853f2ddc14f42df9e7a3cfc5228a4702490ace41582b285bb0b8409942d1824a203449a42cf968a04b2166ca8d17822a4a165ce831d310b2677c814d1df50b167c882c4854f0a9c7cd42c5854e3e62150cb1105422dcc14142b78bf6169a159c299127d0ab679e84531e7d0aae4388bcb10dd0a9e7ca81551f2d0a8e392872302410a6647d8298853b1eb45e087b2853723045268872852b0a54584429991f204820f8c1f116190a5e45f88c116410a563138bad0c4909ae1358b0e85272684589428d91622f2c457428985422c42081c10316250a1612f81b085070a745884271961e1c643a3426f91fe0482136c7191629024604885dd161d09ae38c826a82e72c340b98491031509ae3a38b0e84d30504388868f0d11099e356812084cb1bb4379825284c7238449f426191662f2445b425f93ae2764090425d918622f4092425b8c562c2212cc4f70975094e4a7825284af0fac1e8825586f20dec08f4103820624c4129c953024909063178b08847f04dc09c8122847b2dec39a423791be238c0904103962624b40818930846b3edc7e341ab835637ea119c1ab1bf1089e0d58df6844b06ac6fa420d835637ca0bbc1771a1d08260bb8d0c840f05dc685420582ee3422100c1771a0d05ee0bd8d0083ff05ec67f41f382f633f20f7c17b19f507b60bd8cf882ff05fc67141eb82fe33820f3c17f19bd07860bf8cdc83b305fc66d41d78016334a0e3c18f18f907160c78c7a8387063c63c41c1831e31da0dfc18118b5061e0c38c4a837b061c6244189831230f20ccc189187505f6616819902fa307a0ddc199183506e6581869c836f2c1c2ef41b5960e15d20d9caa70b761cd20d8c82b144106ae6f780011be1069e4ba83ef07a9062e0f38b0c830b314c62a81838b7a2c4a0bfccd7028233620bdccf519ee05d658681750d5e2c3a0bccce516ba339a0bbcd03028a3412065c60b01962c4208cccc31982325c5aa8c98821b0434656400b801632f4656816b001606340c78cbd023231b463e8c8f0016063c0c08cbd023232fc6528ca7192e32646458c7b034e31aa0b5cc8116a6320a08cccad18c62d1c632400b835604640c78c7f031a31c40c58c61030e31440bc817702f605fc0c1816b00163f147e18be08017002c5f7416b82d62ff20c1c183180d05fe0bf8c1482f705ec612417782ee30d20bcc185188504660c7818d0302061c0c48c93192a32046418c7d18da31bc6318c5d189630f408c817d02f2307460f8c19181a02046054119985a046461341ab831e06340c08ca91956325c64c81a3191e31f463781a798b6314c5a08c548347326464b8c81169e320a0ccc1991812049c605419982f230320c7cc73028631d20c6c1810316317a0c0c18d031e06040be8179185e30c46148c1d183e3064606807f1815063e0c48c3e831b061c626418b831606240c28c408317061c6274189986e000c61c4187988a04d4623418582ee0604619417782f605dc611417b82fe05ec609417f830605fc6024183830606147e18fc117bd06160058bec830705ac5fd418182ee05f4610417782f605dc608417b82fe05ec601417f82fe06047e08fbf17b906060058bea82ff05ac5fc417d82ee05e4607417782f605dc600417b82f605f47df8fbd17b505f60058be882f705ac5fb417982ee2ffc0bc817b1f763ee45eb417b80162f920bcc16b17e505de0bb81791f7a3eec5ec417980162f9a0bbcbf502d72c145f8400b96022f8a004c0091732002a0b4c009172e002a0aac009172a002a0a7c0091726002a0a6c0091722002a003c00916fe002a002c0051662001a0a2c005165e001a0a1c005165a001a001c0051656001a000c0011652000a0a0c001164e000a09ac001164a000a093c0011646000a092cb0716062c72091cb0516022c6a090cb03160e2c6208fcb01160a2c5a08ec00b15fe002208dc00b15fa002208bc00b15ee002208acaf10015044e573800a822329a4005410f938a002a085c843000d042641f8006820720ec00341019072001a07ec7f9000503e63f7800a81ef1fac00540f58d8e001a078c6c5000d03be360800681db1afc00340e98d76001a073c6b9000d036e35b800681b31ad400340cf8d06000a061c67f000502fe2fc8006817317dc00340b58bea001a054c5f3000d029e2f78006814b17b400340a38bd2001a050c5a10005027e2cd8002813b164c003409b8b1e001a04cc58b000d025e2c48006812b161400340938b06001a045c5510005021e2a480028107151c00140818a8a000a03fc543000501ee003853f000901e6003853d000901d60038539000901be0038537000901b60018535000101ae0018533000101a600185310001019e001852f00010196001852d0001018e001852b0001018600485250015017e00485190015017628a800880b7142400440598a0e002202bc5030011015627e800880a712a4004404d894e0022024c33500090116199800480870cc40024039865a001201ac18d000900ce0c580048063029c002402f81460012015c09f000900a604e8004804f026c002402581320012011c097000900860378000803f01a4000401d80c6000200dc05b00090066002801d000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfce73c83f19cc60d2e7268349867238e2103ce0b040d0816704820483e7381c0f943459c0607ba19cc20d068a0d2470083391c210d261a48e1e868b0d1471641ab9ba206aa0f0cdcf03c107066e681c085d337240de420d87ce08341a58dc705d2375a1a5c34b1bc90f9e6d883e59b360f8e6c283dd9ade0f6e6b083d79a96080669b81ed8342348a0ecccc7033106861a081a1040207b46748cc503b106860d08d14868332bc19dcc851935061660c8184846b305c0c241c7846a071c19d8fac838f071c7da4235846a0d0419d8faa8683071c7d9414f829e3dbc1a08f64829f053c7bc435186a23db41a08f6286a3053c7bb4337866e3dac1a08f60866f053c7ba423384660d0c77b423385923c12113c22706863bd2113c2c91e05089611283431de108961648efe840f081c11283391c3108961a48e26840f0d1471a4205840a081c19c8e16840f0d247124205868a38ca0f9c1f3040a0ce470a42058692388a0f9c3451c6107be0f781f30672384a0f9c3491c4107be1a28e2e835706ac0f782e91bbd07be1a58dec83c308cc0f082e91bb907861a58dea8383089c0e082e91bb507061a58de8837b08940de82e91bb106f61a58de6837706ec10380b319da07ca0ddc1a11a3106660cc820503de078467541998342345a0c2c1c1066e06140de819903760d421e5cf6714c63da20bdc4d509d605ea18cc135011e0c620a8c141034a05b40a8432990420ca21dec00110a6209c3ff4071826a01dc03843b7880225b41ea43b5826a02ac0478070876715844258876864704d419142e382820b8a183cb090c060c1a15bc135056d0ec65848629174a090201cc039008a10b21d7c1cd16b2073a167c2cf02610a7614e8b10875b130458a43ab89862c521d4c74f161d0e9e3a58b0e874b1d3458743a3800e1fca1d0c0010ffd05560aa8acc873f0014422439d82d2144207fc0ff16110e6e3138b088733189458443978c522c221cac7af16210e4e3d58b10872324cc589438f925e2c4a0dbc091036d0e364988b128717000c2cb4389829a272a1c3c14102a10e160a68408828b05143644127826a01c207dc0fb161100b6093802c83d307a4586438382821a221c0c16915d90dfe5468b1486ef2a2458a43758f622c421b9ca8f16290d9e25e8b14854b0a9458841e7826a169a0e1c7b3162106263d68b1082d71ea458840098012145a059c1e70166332c6618cc102d602cc66581191982330c6668661195a32c464e81891902032c641416b827e2c22059c367038632b40b5837306ce02cc0c48c9f190a070419b8185037a06641a881bb182e2cd460c437386ce2c2464c8c9d016606220b5cc97193a05ac0c440b3990202cc64142d9841e0b641544371962a1c6418f436f818e031408f436d96121efc2dd825a86d70fbc4c783d284c720ac131435186a230aa0e1c1c319690c061808f8c86d30c047c54367838632da0c2c18518ad0cde19b8c6686cb2c4c40989a31259093e1258b5f049d0d8e6cb875d1b310d7675889551d650cb66cb87631b310ba66ea81771ba509666d28da71b2e36646c58b7d1b0508c672f88c51cc108be3a38b0e83af0f3c5a683d8838b095426241bf84ba0cb409241a381920aa20c7caa115362c820c6c3d5170a0f3a0c0c951129a2c820bfc259162905ee54788e1162505e624b819708e905de1748b0c821b08c4117811e820f049c2a940d1961e1aac3ab874a801705e41ae817702f6061c679817f038a06fc0058181031a063c6698cc119aa32040d18107190632046618cc118a6315406886171611041e62d8c6f021a3204660810718c5043663e8c6b18f63244652810d197106fe0df8c8b03ae046465041c583ae04640e28ca51976002c66a435d834234720bccd311a5e0d740bc8d2086bb061c67781ff041207ae0d08d1a830f07ac1ae81c31976061c0e28ca686bb33440e18cb5195a333c6618b571981070e0c38ca31942068c0c4c17d190d061e0be81bf191905f60e1835d06c6061c0c4835102f90d8e0c28c5886bb0cdc6344351984e0144614434b9bc2001c6f143499c36001470e43459c52213471543439dd6100477643419eba12047af430186023e2426b8f8686030c0458a433b9f4e05a47d441c79f5e00247d841c5837e32440e38337031a31b20dfc1c5067606140df433b866e31aa0c2cc53030a2c240428c54834334440d08d12867338344168e0e8523365c1488d98866f318c0488c64866b330466186750cde0492199ce591cda39bc72f8e611ca62e3472543318ab6189a197c14302450cb6406887886571d643ab825c864b231c1924329948a28aa193cf3d08b23cfa192c8cb02490c8e47785b10b4d0c864958b12863f2c545448bcf152109ce1398b0e8047008c0138248863b0844109811e863718b4584415d832e05740fa81d08633084c038405180a22c3218ac92d162509e613c812286233cf451b8f3e861f092459e824c861b11c45c5846a861319dc33c8b20860f16c4313426f920209ba182cb110d961c8c3d54303909e0482180cf871f122aa458942ff8f861eaa17ec76916410bee51c8a3f16410be66a68d6285ef365c13e8d9885eb2c3c355874685e717343a642e78d5a0b9a178c9491756250a177c93516250bb6248846885d7117c58f42e784be0b965128bc914510b8e3488688829f)) (q (ReplayFast.packedGroup 6 0xd461e5835086870f2c1a1443d9e0e10f221ccf070871089e23c8226846711e476c82328b373c1c78745999e0e3c422cbc6030c0e04822cac9a50701164e40a8b1282e305c41c3401b8396006c0e8459185ee36922c7c7790eea04922c6ca6308d1086e413821a871b0e3c5e1838c8b1723b447781208b1312440b7818a8a9b2a8c2a641f183d22db40f84499807e0af424c4587892e06b423445859b2e0a3c6cc4583962a1c641bb45818e322c3a2bfc5d1128515f6661866119810b5e25489cd05c90a9658881a905ae0a92100c185046a34d4100457b935a262a0c1c81503060c522a2c163007e12240ea40b793760edc1ec80b708cd1016423884b0241002e11a8405001634cc29f400b8376002a11acce502ca339a0c2c1850a8a2c242b582348a5b14b45894579934e2c22278c4f1162500de01b847f0aef058c0e54575998604fc660409f813e020409044ff89fe2c3a2b6c0370059158658988150b760c522adcba505dd11d6248847485432c440d4809d85b60a8204dc09d01360e622a9c4c70989154623f846a806700cc091452784ba149a2a7c25d024a203c43c454d939a0dfa292c52510f1145e46180f489ef13dc262428396220b5c14140a5927e145c4a480a50249152e2ec893e8a933cdc223835f0a8f3d1c7a482ad1e523cc2105cd4704163522179cd970ece36620cccb0f04ba0cac179417d84ba22e208cc17d023206622a2c235008206122a1ce3f1ca515066a386f11a9114fe6a381fd1a9107360918493007a073229ec5d5024114ee78e8f3086272c4c40a8b01062514e60f582088a6f35b46ba453589aa1312299cd970ed63662298c163085d02a617780a90629086e40183a08433086410d811e8a5f22cc5e388b481eb159c52b850481cf039c07a8a2288f33b6c23c8edc8a5b37f440a8dfe8a572524052893e8a531a2c1c1451d8eaa1472293c125037e2034292cb9f10ed148e5878757045114862b982608a3f0e0c090451d8eb62c8228dcea91d7d146658882db050706a41414517903e252408488b88a23144412989448a2b013458f451384ba049440f88b88a23174427e450f9e42143679a8f468a170ff40eb435f88920d0c15383f703d60b14104435b86b60d7c0eb45098eb20492283cd751b1514164398bc310e9140e2d981e68a0316e449b44ff8eb217441d244fd84a6049440f894889f7200c09044f981ea03a41d444f390e2026c43c42d19626040c12985b905a113c61298125101a0e42186c47f061913b623f817889d32c4c4098ab50629139e2b48a5110e1139658489a10ad22c242dd87cf0735138626e842e895712ac58744df816e02ec08f44db94c611b226cca63092e22ba247c22d0456119a114c6ab0751074e114848e839b07345ad81d288bf09743b2845e89af088c110846689a7157408344cf8336047a264c2d70551130e36686cb024113062af8106897f055c0b78386897b2c2405b80fa8977055c0c8838685c71b2c17144579626204c22b44b1824a097441088b8895f273c4e88120895b11f425144ab8b9a1d641d244a5939e1292247c0bd091d12a65198a350249129e0c18b08894b20241de44a388d62db4239449f806e02ec0ca802c893b08b4115811e81f72c2415e807701f5126e0b68386893312240b181c983922d9c0e5449383ea07e4091448f85ae0ad40c982a8891711f423544838c1a079a23cc9a31625119e1a6834f023d11964e989d50241117e14b875f04b9116641283a088af2c4c4c7831488ab3c6479642259e163b8411244539d6e3b2a0f7c1ef1d4d11467468ea6889f3a34750444d9cca39ea0dec1bd1c9d0fce71d8e4e868b38ec72a42e985d20d121f8cd9d1b650f9e6ce8db887cb0f5c6c343e39ae2361a1a5cd711b1908061008d628343068469f43499a4a34fa19cc1a11a7108366928d3883df07bc1f98e8e83df07bc1f88e7c83df07bc1a58e6683df06f41a48e50837b0ce40de81ef041a381219cc3391c7906f61f181bd07ce372a1f1c3dd07ca36d21eec3db07c6367a1edc3d707ba36221ebc3d707b635ca1ebc20107ae3592100c1ed0402353a0f6c1a103da34ea0d0c1d90342349a173c06900ca0b9a0b4c7d102d2267c52a8ab315d9112e3f386a488071f9c2c0434195c6292a19dcae30bc50c0628684a282fb05f4201419982fa32c40cc8341199107660be81d9067632ca0a7c14f06010fd61fa830087f7053c1fd444987ea0fea223cf3b1e99111679c8f4c88833cec7a5443f9e723d2a21ecf131e4d10e67898f24886b3b5c11944339d5e3b12212cead1d89108e7578ec288433ab4761441f9d063a6a20ece851d31106e72d8e708833397473844179cba39ca20ac2071c8d06ae6df81aa882337040d5440f9b2a36a2206cd931b5110266ca8daa880f35ac6be400b8016356a202c00b1ab1100e65881d882fb100c0be8c888807321464f41c79f3e071a104cf9d038d07fe7cf8fa283d73e747d140b38166350a0ddc0b31a81002e059800b1a89061e0dd8d288167100c0f5820903fe02cc0c38cf0880706ec6964401837634aa0e3cfa1038d0a9e7c982a686033e1418043fb9f060c021b4cf8106d10fde7bf8368829f3d6c0a743f59eb2053a1a8cf5706a10d0e7aa8350866f3d4419b42339dd208ca113cee7044d0b2677282c906863bca164c2c91e01) (ReplayFast.packedGroup 6 0x18e431385f703dd0a9e7c782a6858b3e3c162465f8c7e39fa32dc6391ad1196631c8d668caf18fc74042b9857207dc0e84655934215ac1cd44e9934213a2328c82109622e8445a464b937215c428942d3937215cc457410185a62c7a04dc09b04a6049408083908c9320ac51543ab962a0eac5bc836687b30ff41e743d187a22d441ec45098eae1422323c159070d00ee01d802c8a2b058c26a8428886310b428a80578852015c2164055962a131c1d580550861191617b8d808c87368c6b683e28c832a8c5894287850e2c7a1f3c3e70381122624481ca8093012401a812288a7114c725463f962639d44728e768483096c5ce824085031d741408b0e85170a3c14581228937056424d463d9626203431146399aba085c6af4591890a128a10fcb0f1b06363c2c84217843e2c4438d8217161d09de13b824e8c43268431046358b8a3cd2317c85310aa0482267c19f099d113e1f882e8844b113c112462d904222d213fcd9704fe36622e5cd6d05ee35d42e5462b89aa0932236c4d50a6107b63138cad0aea07b2178c48108d906de17881b7128518a61be83ce89ef056c0a841d98c4e076427b46279902030464146059aee362c30246258bda395a311cb13134216ec190450f8bc6143a298c47f0a6115f6384870b024107660ec81190afa32b2310c55d10ed1876242846c871f02141c745b18b62048230dc1a5035a09521f4c19f033609521efc3df07d118660e08da11b6d185e0ac8428846b2c4c2dd8234838317dc0e042e98bee0ba20f0c5f703c110462fb8410835717dc0d541bd8bee06f211acb13154e0c52063cf29040e3cd411a84471e3a0d7c78a83111e8d00b6063804b005911be23f846e8c232c244d085690735183e58a8aa711c20dfa306c347083b125c23442799c7e396419984171d02107474a84211d52100475f843f0bc609e41af4567962a2b6c47983768a6f369412c83630a6d0a9612e81bf0ace1412141cb11054a2d2c141460b9a8e1be46a4460585ee3682268c4d1073918065108bd31445004600a801104a911567a18f4506223c5422a45f59e7a3cfc52385f48b472a8c2d1410382062c4a2fec0050249041603e81048b8702141cd41038b86040a2fdcadb0b5509d613d8275163d174e04685d287071ab41c145f98cd619c416f45f79b8a0b046e140b3816634d469e45f59e7a16a479f451f8c0e134a232c4650a3d0b6615780c9033a0b622f9cb71048917c60fd81f7163d16662d881e68a5b24fc5e68940853f06a41544289962202f415a8b11053e0a2221ecec707a60f7c5898e8705d6114421f8ec10bc6171479a8f4707f60a9c29c82c507ee0d447a18f311e3a0b241ae8eba87d30fa458f440f962203241504409881e10246cb8d991b1e360c5be8d80814f0e5c053839a88730ac410e82a8846708cc21e41f3846610e20e0c1c103e506ee0dd8d54816702cc6ab443d8b3210f2103c5991e450816102852d040e39222f7c2051c8917b61028e42844f3b5411344c9856202f40d484c88b8f23842e34545857a151210dc847043516260d285888a9b153458a44838e1616cc24144bf832212fa256c33d095902b602580ac8b53118c2d4438d871a2c4a0f8c1f1161917ae384868f0d960e0a252c8e709490d261ee8348825f023409740cb8e0a032a2f4caa706e5179e2b288768bcb2c54470854c8bc73b4c11345e191c225122efc8e1162917763498382856f16c415b45c7954e1c1c54a40cb8b66171a060c0c101962c22273c81309cd04c60978b37026110062008438815b02b40ca856c8bb70d7458945d3825e2ce4099459b9d760b262cd8ecf059100be584825b17360c6a014c029005d06260c48bbf0725114e72f8b8d1cc10896229822486072144181402f805e09221bacb110faa1eec1ca416b962205ac5d783748057091c015824c8b9b2c3c6c083630b97362c6d040cd819a119a27bcb09193213da287c34304f3166428741d5807a07e40ea427784ee09e22e4c8f111ea04822e3c8f50bae079a193cd971b320cb43b68b2084b3369c12c8d811b150bce179853302490bae79e8f3f064e0baa2c7cd970b1e3662055c0ab015a047a2d4c461024629142d445c58b323c822e1c5b70249170630a8613024116fe0948b49025516f6048893e8b5f26b449f42ff9622130c17f406380ce018c2d78b10845f1f6411744a78f7e16ec1cd4085810a129a2d7c7bd09860e4a2d6c70d154e2a522d5c719152916a60018124874320a41d045a782ae169615e82468b47273454a4025825a009409445a1846239a2084c87909e60424092455b827604f458f4549805e00a412244f78aea076223cc4d509ed10d65898aa70ac10f2e589855b071d08d61e58548830f08d469a8b0d1a4214fc0c38d3d1aa10d7e1e5835e87eb0f2c1fa440188f210d2112cf0708f2089219bc3cb066d0b2623c82c887bb08d420042e98a5a0ba20f9c52d03e5061611a818507ba36e2102c52d040910562968414837708d40dd459f846a061a0d0c185046a0682059c235016506f60c282350a5a06f21f2c235030a0f921edc235030a0f6a19cc185046a0ce22cec185046a0f746d941ed846a06140f641d9846a06140ec4119846a061408c43d7846a06141eb8d8c880f002c20341ef846a14b40c281ee88930f2c224414f8796053a1fdc3cb07f5))) (q (q (ReplayFast.packedGroup 6 0xd3c38f84668cdf230c38b46678cde199c12e87178a5e024c43b42e9961a2c3c2488497032e298c36a81750d561ab42d1872d105621342338717026a04842bf825d05d2104a396c47f09451ca639484ba8e572ad40844359807e0d62343c4cf08d504262dc8686815302a408482ee89630974258857104c1089e75d82268e53055c0ed81d0856b02bc15a4591867a1642393c15702a10a26588819d05111c862f78e568e3f09541da450192a6140238dc6a505b236b21c8c5b707211c5e4e786888e2b20241d045098e02142439a420989d62a8c1b341eb83d608222e6c5cd0d491c4e58489a10aba129a1cecbc70afd0ad615a819307391c4608c820c8e1f395c385ce6d0cb105fe12a817e8cd3023c0934325864a19a20f9ceab08a207ca0d1c19303451c1e78f8f311e920d0c0a781ff038e1ae419b82ad1e851c0e71b86fa8dab20ac300434b9ada35d41a586d48dff3aac75f46fd8a5e024c282438587c20e1237dc3450462197a162cf43058919fe30986c6832b35b41ed844f0c8a0652334c6730711195e03c806f02051046301867e850f365c6cc8291050d08162088204835706ac102441588221052153c1ab082907fe15381fe83d70a9c0f5441f8cae107a32dc6571d2d196632b8e94837706ec32d40b38166196a0f0cdbd03c119566a986588c0b1814587402f805e2c2204dc09b16250f6606083d88bbb19a458944e991c613a222cc8df08b1162632a8b088993083c264445d93a217721a8c351162509061208b0885c7162458641b98e2a274435682e2809305940dc40318062012222dc45b08ba08fa197c1f9065d1afe7488eab1d7e114435f46c7931e15ea16ac55b05aa2c7a012c177004918166c1821f0c0a36ec6db81e10d8d07ce75f8ebb03e50ed603b83b480b3016421346618cc23cfa117cb0f0bb208ba2cec085024d140e26a8366867f3afc74e8ea880770cfc01d440388062972225c44b14b90ba62b7852e8113175c2814073811201ca0cac59d05d100ee0ca803a8d8b1b1479e46f9947a3cfa37bc49b04a91bd66d083e68b433a74752441384a612a4209812483830a8c2d04185830a0702253c4a716111bc62548a2a8ddf2c3c3568703074d1bb626a8366856f175415b450d887e14321c8c95307211bae17c834a8dd33a94373cebf0d7d1b067488eab08a23afc75d85e30d8114e67a18343066e14e2372c3430589104e4118811073d102e20584130dc7074459981ce830f061c32c435987d60d62266c08507190da6661814719810b160a78337054e0da40ff82c5038d121e2758314858f121c26682c6873b0b6c15442c787da0b1c1ce46a1901a22f443b414982921a821f8c3f105d10cbe79e8f3f05be118c230832e8937064424d46e185c204a236fc2071e6906d602881b487e31af41f845dd8e06177204cc099073516a652385a88d9f34845868d350a7e1b3a36dce530cbd1b6610c82a88daf058c24384e308511b5632182f71b41122601f84888107020c09046d39b760782315c1630c551b466a886588cbf39a432f46cf841a0be2364c2210446047a363c5ed038209e20dfc9a1037d1b1634e8f3e8d7f178c75d86be8d331aac51a86990eae0512124c24916b2092a361c2f91aed1b0611986bf8592031a35ec2f907c51aee3558a4705c91ae61b482c48d6f0f8c22746b59cd2197c7484669954619a2179c28b000a0bca321cd770c851ace00283348c8736042e68d8b0c851ac67488f1d0d5f3a942cd46a59b6e0702351c085062901ce03981268d43052c58f45f796121efc2fb44d1857e13420f9c1f3044e1a7e21f85c50a1b14341af41a3855e08740d1469d88c2118c091409d9622032404e41bf84ba06fa34dc56510e5144e1298513024a09745e3880d073d177635685dc85ab0b54096449b8456126a34bc6ab148e288a349cab3155e2c82348c12109071754241468b87da0e721f9c3f308991a2640183a08d0f254c1c642819b2e0a046cc40d59d3a0d7406a468582b60e1a341c21d0725146658880c90a310ca619481248d03204c190457f92a615fa33fc71709d119f604885028cf729141cf40998132096a05fc0bf04b913a62eb859883470b6c0d141c385820abc0e143d98c120f6222cc80908b10d462dd84e881ab10841a88401087d034e06a80d28a73053c1b485388b47088431345a191c2168a069c0d303950d467258e410666394c32b85a11d2a0d42337c07500f2199a334c81306290a2e6cb828b1b31199e2548a2b05ca2084355812486a33aa432f8ebf1d220d42313c157070d06fe2828565037d0c6e0b18626805f00bc18d856b0395194632881248aa713bc2a946658aca198e04a83988cc328f45218b208c7f22d45d088b88c73291409244559056115229cc2a7058a14e222ac9b90bb214b21fdcf291e6211521a8cea50bc63aec2e282c91e6a3c747a38f3107f63d0c15383510a720fde1fb82c48c4f13ac55184288bef16ec2728655039509e631f8f8f04f1031e7c780c6887b3e3c21e42018c72189c100435f9f1e0d7a226c63f0899061631386390309107e31f841e859718fc16541a18c4e06820dec6270c7206f21f2c6270c720f921edc6270c720f6a19cc6270671167631386390b390466313811885f318e417c43d78c72189c1eb44078c72101a005c639001635ac6bf41ef8c7e) (ReplayFast.packedGroup 6 0x2a8c5e7847f0d162a9c5398f7b1e2a2a642758bc115ae2b441478b0901062c340cb8adb15461834553869d051e2c244d0811b13762f3c23f864f06be1a2c0b18a731ef63c545378a9909d63d3c5e08ad715a215ac18380d51612046c5e08ad715a202141cd8399052a03042cb879301f20c240988141012200741d2811f00960b3a06ac10b161215ac1188e4b1a42167c0598b0d0a7e34d469e86d11af635b46ba8d9104b2002c2048c9703b21b3c1a581e1040a106c08d89bb1e52065c763811d055e36b435285ef1cae39b420f83570cba0c242fc8cad1982065474380d4823b07440fe8b09134213ac123824516e22c3c3ea8763074a0e8c1d480a30ce21ab43558597024a0e6c4108a45101a1cb2085c4270b260d541d988770556048444b888f14b228841f78a5b0d5a1aa419d83410ea6292408581b681070ebc041811b01f203dc32e83090ebe13dc23883a503be077409540838b6226e46618b0d032e18341188e4b1a42167c059853f1a6a34f43688d7b1ada35d46c882590016102464b81d90d9e0d2c0f082050836058c23f81cb055e36b435285ef1cae39b420f82bf075e07e458489a1023a046c327835f1e521a2c15c8ec71e9e32b40ca8e411ca6197c32d836f01061d840de860d042600a474386c501a906f65878d81064e06f42268e931d5610cc20081ef067a058424a843c810704c4048875d16122c3c3ea82710d5a165c1cb81c30b32020a0f7ce4b1ca6197c32d81bd089a3a4c7558e3703de0d743734761823e119c01645b1961226840cb8bcf08fe0d7c0a08597063612b4351825b0b2618842d8412b812204aa3afc36f026202441d2875d859e023c025811e86af2c242b589a1192e08c47258ec719860e5c1cc80c10bfe24646568e871d66065432c8e410846394c200865f0d7e0fcc71b833d06ae0f4a147c197154611fc3458aa702c613ac5e08577057a00dc01e815d03a207f43ac875b024600ac03e831d048a2c3c14787d5074618dc1d2475b88fe010c18d475988fe058c217469d832e2a8c23f864f02c629bc54c84eb15ae2b4414b888510fe28841f780e904ba050c34e81f90036073c15e8b09134216dc335856b07311a7634e842e8ea7164c58489a107211d46656857506710c1e58489a1060d1d3e3ea86b707451d3658787d507521ade3b0845e8c9f124423846379376024431b80b1027e04c22bcce3707e511ee58485b708f50fbe5378a2a84170fbc2bc41f38cb2108c0f942039a8e3524586820b04051916048864f025100de15e803687b720ac296418f892a11c20aac18f02a90be66b68b0f1b060bdc35b418583b20f7469e86d1041a0be41a58d6d07b6061432283e68e97294439b4749868e13b223dcb09134215a41cc42c390921b1a0ffc47b058607fa2d2c1630b491d1e58a825f063d02ae055811e8e8b097c1c140ab8d9202ac039473193760b52396c919073d1ca616584208d07085c34142bb8f8a0aea38ac7d503011c4e4e7871485a32a9c168470f8d92140a273c9a109cd17ae35685ea8df32c543868aa706e513de10884f68d4f047c18e84f687271f0c1c945e9962a1c641b943938b2e0e4a101c20302450aee4cf82ba87032c5438685e885772b4454f838084972c7c13a82bb04951a4605881308197184c065446f832e11ba346c0910b3905560aa8b208c3b08dc348440b835a102a25fc221097d174e29f86d08b0f3d3c1a1450b844601c21c2c3470a150c3e2ea893e82c3065c30e40af815e0e1201ac161061e00d4217416f834a08840b786848a5304dc2e944658d5214a221cc4970b0e102c234442d8df23cf2205c1a5023d0e160d482db08710d7e4eb821a825f04dc09740459b420782018cd9705220a2c14380310ab601141c242438bda1c3a0c9c6a70d1a11920a6cb090c0e1c4a066c5d90749015e23f8057161a1c9c5b684d506fa11ac26b88e106cd015e58a88e1161a125c3a282311c9638dc690859f0166002c29f8491161e1154656811906921b446bd84091b02363c29b841508362c54415857f06ba3a7453181930e32153423f8b6d0e5a2b6c3458ec715a22b5c0b182b91e2a3d3c24a848d1ef611ac36b86a3085210b402b8431019a1a5c0a683f91b5a3a1c12e82cb0a5e1084028840106be35b4121840b0ab602c4223c1dd02590d7e7948d81161e35d429b8d8b0da617b472b8e6d0cb23aa475f85e3018e17141648f351d76111c752835f1d223d1c32f8f3f1ca628f471f83270c3103361a7847f16da1cc4157821903ba1ca406682a88e8b12b4586429f84320a7a0f6cb09193207b2311cbcd0c451d0e736841e8327064c586474185a6097a39fc19507ca0d8c227473d902614520c9cb110326027239dc47f0e630abc39847398902121439bc81310e11cce409887a87e7392c11883f28e63058c0e843d187d60f42397c3e107f20f522fbc9a10aba0aaa29cc5c51e3a3cd479885470a7115de15e857684872c2458a8aa706fe275c4ec84290b2e090c2fb472d962a1c6418d83728d170d342354235934208d20ffc4e30d15071e0ff81c68e4f0ba423f8514821b043415a45fb84be17ea38fc4eb154e0eaa351c84d08d50ba6586881305d2085439386a3161a0ba410a87270e2e11fc25146a39612268438f8215069a0d3c233836f04aa0c6410486a28e3f11fc2514717842a)) (q (ReplayFast.packedGroup 6 0x96420a835d1e523b1c7a786e303f207f40ef81dd007a04fc09b86c500b611fc56d88e108e2298c351882b06ba3ca47638f4f15ae2b444dd88b91d3a2524460825d0302039c1d1874f0f2e36b43028e8680b704a474e805b011e1a9a02dcd210b3e02cc0058b0d0a7e34d469e86d11af610240ec86cf1aee364412c8415161e360432183e503c23a1c2f6805b04f101f6470882b12a601840ff82bd032e11fc2bb81630dc61254246882b11c215fc01e8b0f027a035c2ad831d04ea137412840619372173c4a5405f811e1b8202dc18506c60f9a01ec1dd03be02c402d89bb0079016e058803a80b32384351882b13720b4c31f80210962097c46081350baa047c4a584f703021f5c17a403794c611fc0cb816301a600dc02c81df03ba016c4dd89b90075016e47086a31056008401e82b70e8101660e880f3039d00f6099809104c500ee0ef8446806f038407281ca8063298c470837f0362192439380e90b260bbc3378252804f11fc586819717820074470864f08e2298c30686a3003e2b5c5688b09134200c44dc8037161a065c3068ad115ae2f0401889b913762c244d0816308fe2384327847114c6128c1a786a3003e38dc1af882b06ba3ca43458f4f139a27642cb8027161204d427486a7161d009e12f855d072e009c23f81970572125402888870c42164c36b805708621a9c04782e10296031409940278a5e041c46088c304ba1e3c16f80e7004e288c1d48a4109ee0c243af403786fe06c4324872701d2164c12e81bf0cde14bc31089eb022206d42018a5880632c2423f8b0d032e2384327847114c61834351835f1056136401080310ae6276415b81208063058c586819708fe193c00f8e370c1a20ac1ae8f290d163d3c14680510042273423584710d460d3c24684951172230c12e82df01ce0ae40138a23148e2904217829709c613743a68b1f0d4e023c17083f9018a04a2013cd990462392c690859f01662c3429f8d351a7a1b446bd8c9703b21b3c6bb8d9104b2002c204841508362c2406c86ab03662c3c6c18d6d06960b6438d83e303c236b42f78e3f089e0ccc1f986fb1d0e107c74981f2804320ac0d8864901d21a8c0be401f867a11aa00ecb0d032e2b6c56b8ad1179e29cc5378f7b08fe18343278031161a065c551847f0c9e058c5378a9909d62b5c568801d003e043c5908a5f0c9228f4217401f961a26ec0cb8aa308fe2a9c0b184eb003e0af43ac815d0eb607342a4807d048a009c4dc8690803f330c586869d1376065c56d8aa30c1a08c423f864f1c9634842cf80b30a7e34d469e86d11af62a9c6b68d751b2209640b182b914e63dec78a84eb1d8e3d3c0058409192e16c40ec86cf06960784102841b137232b40c285ef1cae39b420f801f1c6e38fc729865f0cb600dc58489a114e63dec5518f15154e3d3c56d856b06ae00841cb403783960abc6d6819507e60d7421184010d7e3a1a018c031032e11fc3458aa702c613ac3d382af039604742c48085048e08641a784a2806336b40188499067a2c2426d89a1105606c4324828d0a56252407489190cca13f2018cb0d032e2a8c30682311c9634842cf80b30a7e34d469e86d11af62a9c6b68d751b22096400584091c6e105420d847f0c9e1a2c0b18f1509d63b1c7a786d30bda395c736841f006200f41188e4b1a42167c0598b0d0a7e34d469e86d11af62a9c6b68d751b22096400584091c6e105420d86d30bda395c736841f1e522a8c78a8bcf153213ac01d82311c9634842cf80b3161a14fc69a8d3d0da235ec6b68d751b2209640058409082a106c36985ed1cae39b420f847f032e058c15c8f150aee0af40ff803701d607441238245063a2c3c6c0805902321b3c1a583e30d4a38fc729865f0106017c030829100b60bac2278eb107e63a4c06a403b992e0764367834b0d4a38fc729865f007608c4725859f016634f43688d7b1ada35d46c882590da617b472b8e6d0cb63a74754403b818e00ec13140c78462392c729865f0cb610cc2008e3707e60d7435f8e86807b2c2464c82bd03fe00dc0ec81d10d9e0d2c3528e3f1ca6197c32d803d00b2020c587827b01f100f608d8d8101060a441ae8423080215d40f74031961a065c551847f0d16193c306853f1a42167c69a8d3d0da22a9c6b68d7502c613ac7a780c70d4a0d2c36781d91932325c2bb82bd03fe00dc075803d03a2091c0fd831d1b02063c6c5853100623682063c2311c9638dc71f8e530cbe2a8c1188e4b1c6e34842cf80b3161a14fc69a8d3d0da235ec5538d6d1aea364412c86d30bda395c736865b0016102420a841b083e3c54763835d084610047438e911d563afc2f180c705923aec74e8ea4823b065c39d82af08fe1a2c01b80bd04320aa40ee847082370c74353810b80ee169207cc31d0499035674381f281070ffc1fc85f080b31154656403b905608c4586853f1a6a34840ec86cf05f210442ec8cad032a330c66086750612051c33b867905e6230452f803b1c96167c0598d3d0da235ec6b68d751b2209641a581e10d4a17bc72b8e6d1c6e38fc729865f0cb6002c20482050836107c1ae81b10c92108c35686a905f610046c1833503dd00ee20288b880431e9c6d6401f832e11fc345836f02c60cf40b0803b031a0f4c2468495023e008400f835307be0164124401d961a1a744dd819715b6) (ReplayFast.packedGroup 6 0x2c32131c19b07d20ef2075c2490b8203ac4018b12814b0e7405242498282004c2338b0d094611fa0e8c3e906b5042e2c6840b1619040e09689bb0205020611085a68027042c1bd8013109a075c4dd80c11626098c048850a8027042c58980c107be0cf41bd81d110562c4c04088e10026003406080770d92142c18c80c501222c3c0ca857f089a2c3c38c80d10d560e9c13e84d50491113612e887708fe0a3a1efc37b03ae26ec13180910a15074609a825f06f62c4c06083df0f26074409080770a160c640488b0f0d5a09aa12bc33d04ad0f7e09a825f16262384009800d0b5a01dc36484d50b490f2e47087130381042e58988e101820f7c048837b0a1500a6009800d0d92042a011c029004604c217cc25d05f20f2a004c4950011111e219801a887b1e0c00e4435836e0482219c043085108a610a8534822f097408b8228870f128c5864167956a1a020a9c15302ce0e1a218c47f032e11c207ec9cf08b203f410d442b82ea1b521cec39d115d029e5848569014d109e29f8b0c883b230c37e4419892211c21afc16506bd005e00b860b05e5105e58988e108690e7e4d0801e816f082c4d080b71611031606285bd024d0bbe426834704ba0e7c589884d068e0cf412e8417161a09845e482ef0126141419d8196873f20ac45c42ef824a2034129839e85b70b6c17744179422283445c4411832e1072083c555020d100e12f8b1484fb1d9c13e8b0e86cf2c54470838083170df4470836682d705ac0c543fd88fe0a3a1fdcb130e4e164c18a43f3832e11fc23540bd85b602f2082c13702090fbe04186d280c3254c030436180a20d84146404f809e03cc2df43e7961e0ea43ed871487bf20ac2d74223882e10642298e56802b2c340cb83df0446005423343df88fe11aa106c1d904190bf62c98428822f230445f811705fa117a00ac00f002a1b22027c04f07fa16fa1e5c25d0d36153a1dec46703ad0ede69e86d085cb1b4c10e8dac81e3298c0c740db81b603c417243b59b1e36921d9ce4b04621b6a1d7c5bb0c610e962548a2a858715c416143a189d60d9a1c9c7bf07250e7604b88b88607298c24b89d1135a20ac18184af0c5e0b4a187c33b14550c0e47a830e82ff05fc58a416d82da12ea087c1210606043a1cbc16309110e4e2da82408723298c238435f8b5210aa117cb0f0e3208ba140c8e111ca09ba0b8c15b02e1000e14080028057056c00a86c909aa00aa13fc55f0e95000e1b1858f161e000c13f812286af13ac26a8b1311d20dca1aac5d112a6252a0ccc4ab0a46066432843539056288a1a5c3ff0ab50d0622d855a867712045318470866713fc12e410f8b92043a184c25f0acd0bee08680ad869e02b2018c48100610be65e2887685df0abc36c42e988fe193a166c48d092a2c7a161c8c304c10afe148847114c6288215dc647023d0ae64c78736856f155c083c56f020d064e0c98b11161a06a404e419390aa2b6c30a819316250ac636684c0855717444a988e1073a178214fc9a10ad2294439942958bf2009a148c49108e10a3e2c9873c84f7186c17641f5867a05820afc15f03ea1b8a13cc19708e909be2818b1484b7212c269425985ee14cc58742518ad21f0c318417b89aa05ec58a424d84ba09820ddc1bb1a8e02cc2cf8d2116de35220bec48114b100de1f58036817b02f40be424791c619fa122c3fd137620ac1464235842a11e2039c01300e5086603287448427102c3b041fd8e1e2c520fdc393162107e63768b1483e7212442683ce830b26b40c24117822e1ada087c9cf021d07be46e82c28113238c04441e987222c4a084c1091625078611a8b1283bb1cac58940d58e0e035203dc07b0cad074646f8688839b298c25041cb859a2c520e1c1770c8906f652a82ba8313062458841b791da0d7a0dac213076906ce4718410834f238c241419584160eda00bc019002e080a017c25b058200ba00dc42f003607420c9c8dd0d8d063e2348b6908e5063617d8124830b26ec05883d4806721a412e8865014d006e00d803282fb0ac414f407386de01ca0b5cb6703d105762e8852c80ff14bc03f850482972c5456d88f30bd22f542c1414788fa128a095cb0f0a3a1c041d2411d890211aa08dc17705b60b84588858102d5043e40283a0820716f409940f985fe2c22079c051115d03ae30a861304be048413783bc81cb11fc30b40e1892e11ba06cc49708dd03567948f1f1e620fec7a486e481a72b6c1d540c787ba2c3469a8d3d0ba5020e6ba821f1b2214da03ec47f02c6124c0cb86e280b701940c94059832e11fc345403d962a13541b34037934602a2018c49108e100862d98404803f230c2f3401d803a2c340cb847f0c1a193c00f8f7b14fa12b453f84710d46298c3938037161a007400f8f7b08fe065c2388a6309460d3c30686a3095a29f4327868b178201f40d8802102ea26ec01880b1007900de5848036807b069c12a84b90c8d00de4d085930cde19240d880e904a60f2a00fcb0d032e11fc00f8f151782179453f82e908e1009e3308f3c803f2c340cb847f0d16007447084a308e20d3c00f807900de01ec03e8b091342040a00fc163004e2c345688ad71782065c23f8adb0c1a193c34584a3069e11c453180590aea02c4656801f1c6e34842cf80b3001614fc69a8d3d0da235ec2048037193207643678d771b22)))) (q (q (q (ReplayFast.packedGroup 6 0x3a1c0f28e371c960b2c78a842108023d3c001412d905603dc3c38b13134216ec0bb87bf00a21844128863b027e02c4099812d012226ec2964115868e13b207bc7bf162616ec4d0819708fe03dc58981e508fe05e40cb86a313420144415835b075e045458989a103ca0ebc0cb855100b20d3c37b81fc822b2c3c0d985910aa201641a781fd06fa09541e383c10282070c4a180d104a615bc27d866e81ef2c5455388e10b220e341c086a30f260454568801d0ad2094414d80f703010ef658989a10b26188c2b043af882e0b221d3c347031d05e61a38178873b197c0f143938f7e2b445508594870721940ca88b880cf182403342d196262384168406795b6019a1b8c34709d90d2604883da80073ca47438f151d3a18943858ea91d7e0d242f1865f0b8a394c2868e3f1e7a3cfc30c8461148a000a1b0c5730c390d7e36186ea86a314ac37843378ca632b2194cdad06250c2635d8328821b097c1b84095812a024c18440458a7e32b40718d3d0da21b4c0228dad1b1604343618c9706710b5635c8f4f066d08fe4db89a9025504de3ed87d50d25023604681370265019e47982d480cb0194033823e848f2734123434996263a1c1ae8e910dd10cc65878d8305ee0fc218bc5f905be19cc013431385ee1862168c2d11625057e23f815e861b033c6b68082831f125c0c743098f7e0eba180c2bd02c611fc17ec19703a90bbe4dc854a85cb06dc58942d5932a03aa164c47f0a290aee12a85e4855f26842ee42a9867a0f4214cc6d305ca36b415a42738e86076c2298e52833b067415782a883f7119c176406b80d201ac39281fa82e305c432a8d35041909c64dd83d282d705ac586426986960b72131c6eb0c32071417b822284931b4429f4247954623842d5423f8b2e1f0c198421f8362087a11ec9b90a59088e6c086bc8437121434342199b16011208cc1190caa34d4388421183ca2c4a100c6c3084d07964098ab50c460d42072c40701c903a60d781b10812087c07441a181c606820f1ce6f0cb5076e737841e83b339b432d41d18bde088a0e6c5ef1cb107262f68222838b368c35241bb837635e2005c1bb001502ce0598d78836302cc6bd41af8166002a0d5c20107c506961008d7682e307641a4416d83b20f7208cc119069102de4b680b6810f0324043416786122c5202dc71d00b50596424824682b3059c5894153834a054a093c3931611045e108817081f31c7410c40ed94c60d82015c21102d9003e007802a81131c1404440eb909215ea072c40901c903a636981aa81cb0fbc0d540e382320f7206fcb0f1b060bdc1da40cf961e36041b183b4818f1c0403486cb0d1e0862061c82b1291028627584d50395027e27a8274810f02c406080f880f70b84027401394c61244142400180022c2430380130532180c12f812104362c4a009c0011612004c301860704be20ac0678b0d035e11fc15f4013802611fc2518b0c80e703a432440138026392c0008b090c120cf41188e37010e1e9c6d68c9703b20f74059800b0c06181c1a780a1013e35b46bc8409054e106c26b8a7f0f262a04539834d1e9e097c7638e9d01822c4c743835d036e26841658421024201ec0a0811f00e6030c79480df05ee0c6404281830bba3c5426a85f5080210fc063838306be0b9a063cd831b1e369436985ed1cae39b432c8ea91d7e178c2e28f351e8e0d0c0a781eb0d720cdc7a18f311e3a0b2475d8ea51d22197c7298e3f0d4a031c2e540df8182000458486030c0e097c0438a7315021e4c53f834f067a028458989a1036e048403d80c315ae2b444268b0f022e0e0c173816509f210f427385270a4a145c26a82fc81870d341a78141023e135c11a8b0f07061ab41d4827101da02441778127127a1332050c2551626050421a409f810e037c589800116120d341a786070c0606dc0908141023e023c2dd848f010e2a045398baf013e038c0ba80c3161a08f405040e380022c243038603036e0484043825f04d210f206fcb0f013e2c4a050c2e104e5027e0008b090c0e180c0db812104be17ac21e408780022c244268607010e0f2c589408b852e2c8452f88b8810f0d6c0008b090c0e180c58981b70242050412f88e109ae0d3c12a834d023e01cc26a81c5134211fc298828f087607a42d48648809b024c331401380022c241a383d900220dec1a384391619000600082491056004c060847f036203ac163835b010e26ec4dc808b04c62c4c01d81b703a211ac3458471069e119c0ac804d08fe12cc25c82bb02ea110c3008a23085e118c230823f161a078c0f2812c809b0654397804d08fe11c425a84c705762c34246849503ca0b52026c09f02b22c4c1ad847f105603942178593008610dc026852506260c5c18080a10afe037a050cb0f091e126c26284f50399021e41581b1127e02840758249080a021a04fc74b013e177206fc69704b900ee1f5833d07a500060d8801301d600044dd826301d6030423f8001137626e4009846b0d1611c41a7846702b21b8c01d847f0dc612e415d81db161900ee1ea8b0d0076037c07181c883632384589408b909a075c1f4846a800311fc124882b002624fc05081b1109a022c23581210002133a0d8c0eb010f20ac49f80a106b611fc0e888af014a021c586825f032e106451580e9036107461a3830d03a2063a1adca630862) (ReplayFast.packedGroup 6 0x3dec224416b9ef60fda0accf7d0891054e7be83f6829702140f3408d8a52023209cc4c303e104360868b148263065c174406d855e2c4a035c06b1621016e036805a825b03cc1eb406580ca2c2207cc22102a501a603480f881e705c40d2408d825e02344dd80f2808f04e40238102825711fc233827882270b740988051048903f64dc82c3161e1c040cc40f783421b42078c2cb084502de29f86c30b9a02dc12440db84160fac13f40219c6e078a006c9b90519002e589800b162a1c342f2400b8016003401080ad032e02c441580f70b1a095412281d703e626b40c788ae8043002c07b871680171d240058b1306ce02c45898b0f1056065c010884d0aa1008601089530b7207740ac88e5032a0572010cb0f16260034010800b1026036c10d80f11056065c01089df13d60c3a078c35b0daa1074355816a81b72ad446e898f0a02032c0f7822b0c2a1a6425780da80431244218400b961e052c3808b130bca002c1a3838506f60de421c400b961e1c0458985e5001a2ad4058814b1056051410d881301fa04ac0108b13161e052c0a2821b0422326474385751d8e1e3c3c9845d011210147a7800a8043148c27f82510826044c07889bb04e2225c31486d506ca1ab40104113961e1c04128882b04c222d44dd89b71352297c1b581128257052c5898b0f0e02179400681450436084464c8e87105615d4763884d1e9e002c12888b506b5044e587887910ee044c2ac812b02e6175c133400b8462392c58783631b0234d4005840d1c6e05b469e85d30362033c20a841b059603f438085e5001a0d743c7877d0f2e1f643c9845d1b5a32b43a8808902421b4c09682b103ee173429f8d21003a108c71f873f1efa0ecc2bc86c084371c042f2833d05520dec1bc821a81e30a3407842518a460cca0a5c97b130a2c3c0a5800d10561364218400d800600320b9cb0f0e0205ca126ce3f07663a4200ac5cd002a092615a8dac845726b4424824c843f15d4656873f015e36b207bc22b01ed00ee132803a826f14bc46088bf161e1c045598137043d090e521846c84332c3c6c083630431089614a866d062d087e29788c1118620ac1468b0f0a4608fc2e8816a843b11dc246847083331f640cc420387661ac20fbce371c9608c412141f58efa00720f8c781003904fe0db870d0b76165c4d08251027e04c404883230986097c20280030a3d079664c875083c738fc1d941d382321b0c69a871083a31f6c14b41c385620482099c5410c1604ca0b7ccc30cea33020b5c25d0c5a04920a4ce4b0e42052206ac579044a03520abcd9904fa365a0a4c2310e1505162488430826717f410140b78d86173410e8dac801b00340cb84d70aa1025e71b8703068a078a049c52303860342026c5e31efa1a7a01dc76f028900360288b130076013404b80930e922c244098197001a26b4099400d801a02c4415847f09361bdc1ad86a304ae10741c18876809b0134584803b016e20ac028800d0dee0b1c2a9835b0c0205d417080b102ae05ac39781f7059902de589804d00762c2446e89ad105601440cb847f093605e402c855108e2137c0a483c500bd00ee589804d00a205bc04b8093007626b4099403b8e922c3c58480b10e02065c006847f1056204c1ad86a30daa22e40ba89bb0c8e00ec15d80b70cdd05be0268b0f16261c040288b09001a065c0b7835b0daa05d432382bb04dd05be41588e1139a07741ad83a4826720ac409898f109221dc09981f48293298c181835081d31edc3ea8755074500f601e805582de0dec233827a809b1244218402d8b6600b44a78508805b16cc471838c801b0d3c24f4003805a180c3038b1300062c54386825f0c1d000e58984ad001a2c3c38080030a4613fc026819708fe10c407486a300ae164c1cf404d8006003458787010a462c4c016860909fe097441584ad000217fc06089a10b761efc028856902920a9414f88770a4e12042c98803009a0e1c2cb834f0282095402a872f08620b1c24684950e6204ca006c02d000201640cb8179001a0dec0fe4149909a128c23f4095832e1832016c02d161e1c0458989a1012a16ec001852304a613fc092880d02922c540744149954e238449b40e984ba104c092880d04a6208c33d846c805b00b458a870d162606dc3df80511056238437c860f13b20d84170801d134216ec2728251016204fc081402d962600b42b989a10b7603a438687090afa08dc401848708fe128c1d5834f0ded03a60168ba110562c4c4d080030f7e065c0748149162600b45d089a10b76094431983da829315440bc81d3091e0dec1ca801d04dd03a61b686330a5900b65898051032e00b4058849b058e154402c80ad02f210c4247825501d2023c246855304d100b64d085bb0f7e0db423f849b0aa2016401681790862123c1b78255011e017c24684950aa60b741dc84d1029100b61a780ad005a15ac149839a82ff34f412441798936119c2a8407380e60afa0b9c51d0751055e028817503e10546218835b04be01cc009413394c6125c45c412d8a7e1b0a07bc15702a103a624d805f023d000e028817701ee085c380870d161e000c1718173035a05fa001c0f70f1636b419b80e31a6a34f41248701043e1b4c074812d0f1234843888b0f1b0614fc3618d8b065207443c38b1303de3b1c1ae8e9d0e1a08c47be84ad022a)) (q (ReplayFast.packedGroup 6 0x3a9411386351e8e0d0c211859b08023c740f18f310589017e41589ad06a9015e11881d880172c4c00588dd00be11fc0cb805700162c4c46e8849131e0254218805908d6298c39383cd069e0f2407e85931056127438f8179062a1a3411e405f962a2b6c37c405780162c4c46e806100ae20ac00589ad1626212426a806309aa017c069406383de000402f83aa80c32c5456d86f880bf0d241e1837b06f20f24085807a80af002c5898b0f00ae065c2a8834d069e0f240fe40578196237455381930bf501460f381c6809f108c37f81f0809b20ac17740478d2e0292022c53f076d00960ac8024802b14fc07b400b80162c4c0d3814508fe00544708095094610c44268a6310560b4c006806102a2192a00ac197002a2c542a8805902f20d3c1bd81fc8077108428d84010099009601281ea805b26e429e82b28017002c1a380d880170fcc0168b1500160514415870d1626183c1ad80b1002a0b84426803b13760d9c470812f008e065c0af8123000a2a9c1a7834d021201140738ad1135226dc00e87b7009e23040c0829714820552027c8b500a2017c35340458e1a097409288b50ade014412f843d0cfa04a2005c00b002a02c401d89bb105600b458a8b1311c21c3430789d9154e0cf41a7834d109a1ef40a2819708fe0d6c218813f043a125402283bb0212013c34a80e70e6a07fc15e8163010a03fc1a084e10ab5013e0cb80b104ba1a9c09a805f04be01442af852f06761412022c1b50d4d00ee19e884d005a2c54386801505c22c4c307836715ae2b4402b80630782065c470882b0a5a2524022809112a2253434a804f01162854502803a80c72c4c058834f069a20ac00a852d01220c7403886a680af00b458a8b1306ce2b4456b88e1109a20ac1ad88b9118225240c087b7003900b600a802c808b14ac05284fd0a2e0e42016c0b1032e05e4163835b08620874047837b045a044c24a85530ab50056587801508aa2c4a00ac015094611fa012c34302a50056763800b1e2a2c4c1ae8095004a2c3c1b384ad0462392c71b8d8106c632b40718199069a00b417d8dad054e106c69081190362033c36986250e8614fc02281d3002a38fc1d981d90846100469a88e10862015c2c981451e523d3c74e851b0bc618d42228e8703c23a4464c8ea5043e166c06a404580162c4c04a802506ce12b40168d21086221341ae8f4f1d8e01140018a6300ae04dc1de40459d0e3a74049402d869e0d340128b0f16260d9c380802d0b8e0004044825f017a018a016ce9d00162c4c04a8025161e0d9c2568169008a02dc743834d046238dc725835d1b020d8c65680e303323d3c7638f150a7e051417d8f291b5a0a9c69a841b076e0b2c0d88421019e1004369843f03ee056428d802d038d02de4d489b7161e03a43ea802681273c5472582311c6e36045878363195a038c0cc81190362033c20a841b05961084200834f069a07b414c820103ee146c2f1814f1e3a166c7528e91076638fc2e680bd1b5901165898095035a009458784ad02d20d3c1a6884d10561c042968091008a1aac291875702ee07f447283c11292013c52f83e6808b20ac07a88e503f9009601284a308fd00b62878152804b2c4c1ae800b032e18344158e4b1b022c3c1b18cad01c606642ba87011e9e3b1c78a884d067a38dc11880251a4214fc0a281191e5206c40678415083600b456b8ad103ea09441ad88b90a5e26a40018e87193234d400e82cb01e60f9409687850f6e086437a8dad004e07dc71f873f08460ecc2bc84011d22114421f86ff0b360112016ce9d1d8e002c78a8b1306ba065c306833d0462392c71b8d81161e0d8c65680e30332009469081190362033c20a841b069a2c5417d8dad0da618943a1842108023d3c7438d3503ee1c4428d80b7005901162f18538805b178c71f8203029d009658787011626011455380c7032e183419e81b715a22b5c3de884d016205744dd802500ea1a542918093005a1e4c02881c2804b002c0cb860d1626213419e804515ae2b4458788e1154e05744d489bb1d3a04247438e3706ba36041b18cad01c606640588f4f1d8e3c5412e81450a7e0d6c794852f00a2000c69a8c99076e1d440d886c3019e086420a820b03ee0b2c211851b0802178c31a8445004a0d6c0a281b7035e031c5688ad70f7a0d34426882b14fa000417d8a2b01120a7409087d5056e0632012c17303d605ac1a18f470bea0094074415d91c220ac5878701129203d44a8894d0a461f540454045808a0d3c1a68b1311ca07f2022ce9d00162c5474381970c1a0cf41188e37069e0d344268b1306ba20ac7258d81161e0d8c65680e3033215d47a78ec71e2a15fc29f814506b60bec7948dad1a6a0a9c1db841b03620b2c0678421008a10040fb851b0bc6053c31a8f1d088a166c0ac8ea503d63a440a983b3068638fc7a380b705be1d444618c99000614ba07ac15d04ba029428880f5072106be3d08089098503a64d48b0f0e0213fc21682df004e08fc379863701d106b61a681ad162a186c0fe414f9e2a06bc2a3834302a607ac0a7844503ba0ab4794420b9c9608c420d42079c6e09320f9c6d3059607dc210851b03e310042f1843f0c6a05cc7a381eb03cf0d0c0b541e3840e11020eec5c5088106be2e28f36834b3aac76041a19d5210920ccc1af0819063e0d7840882e7) (ReplayFast.packedGroup 6 0x11b2019c02b00c62c3402d882b007a00045848003161e065c3df8033005600f45848056806711fc1ad86a3051a14bc4db89a9118209741958033024e02e43358393052e090c0aa4067828a2c32032cb1313420b42031c5191619015e58985bb00ad0186275863c807b2c3401e884d094611fa01ecb09161a018401e8f2900b62c4c0338ec700c601d403c82df002600ea031cb0d0026016c4158b0900562c340308003162626842dd87bf161e0a04137857f0136186c03281be8077325c0b68b0d1a6a01140d8818f161200ac1088f1516260d7474382311c9638dc067841508360b2c74e8f4f007607dc3698dad00c5019e30481ee80cb0cec297403d807a2c32031c1a3161901862078b0c80b7045458640518b420692015c02b028a2c3200cc9b9161e176441589410fb21c6411782f5003202fc038402b805e2c240288b0d00b60d341a78b131342204c015846704aa0dbc18c8209010a0c545e6832080b72c3c0288347161200bc589884d10260e7c4d0882b05020d6c0f4860109521aac2894057962623840364051961a065c2a8404f80b60482024c2a1161900be58684ad0009009e2d48352800f0bac0038026800b001458681448037022c11a837b025500660668b0e802b213442483ce802713541d5837b0c3605e2002cb0d000a20ac1ad83a7001a2c4c326823c800b2c24586800516262c54236819708fe1a8c147839f162a065c23f86a3051e0d6c08a81631342135402c8551069e135c0fe86f7050202dc41581e907822c3c01186970b52144a002c005162606dc0098b0d081e2c2400a86070c06007a00acb09161a103c0338ec716260d740028c9702da35b40498e370036005416c8dad054e02cc690817101061b4c0e48d75002614fc7948f1500322c3400d84f7026a119c1f940199a6a08341318e3f039a09cc00c83310df6025c21184011d0e3a447a7802f0af20142017c497068e11ba00cc8e1105611fc0b18719021a17a40bd837510962a7c54c835b0a6210a434b85930c42097414b89b706a9001664b816d1ada024c71b801b002a0b646d682a7016634840b880830da607245868197002611fc5848b131342103c79482311e2a045447083fd1c961a8c74e839f0c4a019c1ae80190e863b1c6c18e8703d200140fb82df0042146c7a78060802b2c3400d8b130026103c71b8c9702da35b405987491c960b646d68049002a360c06f86d30c4a08c4586840f0e92392c64b816d1ada024c71b82d91b5a0a9c20d874300922c242b487c3060e0bdc0db89a11e52019c1ae8ec71a6a01146ba8d8b0c32008402b802f05b2103c2618f4f16121f0c78a80a705fe0c141518405020e0b7c0278e871d2101260cb8b09081e1f0c27b8001042a01640bc861106de023c1bd859c805f181c00fc2a30e8d006e586840f00262c4c58787490e322c244d0882b02f606cc00d8b09161e2c342078b1303661c640db80130f86130c043811b002a0004341819d05fd006e0b1847f032e006408680631096181c2ae831b0d420d6c2988593008619bc34b86210bee049401981430582006a00cc19708fe2384415874913420ff423683910d461a5c33781e90c72144a00ac1b7161206cc38c84c3037a1f0c2b489a1021a018c425860700ca2a6449188770f6a1f540e84013961a103c1188e37192e05b46b6809301662c2456b8ad11782058c0cb847f012a392c58989a11d3a23841ae801916260d7474e8b0d081e0254725847f032e058c56d8ec71e9e2b4456b8f29046238dc78a8c9702da35b404980b316120aac69a80450106105420d8015036e06cc09c819717822b443038597087a097c17386ad00d211940098049018e11a200ac4a30122005442682d9003e36b474381f2802b2c34207809516122c4c155835d00b211fc0cb853f02c62b4456b84a3109a0d3c03d8dad003e024400a8e8680332c3c06f82d9082a36b420d86d30c4a1d0c21080cb1e7a3cfc1128019005e291c3038603175e000412f801d07320dfc23d89231232097416f80890186149437988990715032e207805909ee0dbc1ae88e11d3a268404a8adb1d8e3d3c7948f1507e60d3c2338e8703ee146c0f88a730dee0b240c18318805f2c244d08225012216dc01740919612089400c80910111007e4d08a7d07fa11b41ad801f0611031e42681be809303bc08886dd0092112c0be401595b63b1c7a7801480f7032416d40198ad615a42b2832f039d00561188e4b192e05b46b680931c6e0a9c20d82cb161a360400a86d303ee2c3c6568f291e2a2c240278e91004234d40228d751b16006200accad192e05b46b680b31612020c1da807b002a055c359408b8322045a012cf151e523a44012407b82da35b40598083076a01ec00a40059ada32b408c8d751b16325c0458619038a00141458369035502de1e381f8811704646ba8c971612362c30c81c502ae022a030ce9100c102561a38410812702cc0c740519e2a1bfc22885e30b3618d478e84450a8e0142012cea50bb61bfc01240918f760ec2044c2df085a089401381811336232c4d483888033098c0448619067200640b782f281170cd40d5408984c6186419c807b86d20a2a031c063162901c62ec89b90d5a0acc425852080c723841b9405182e6014202fc8dd00bd00962f186350846166c2008f1d088a3cc47a4802480c3))) (q (q (ReplayFast.packedGroup 6 0x166c75286b50a8618640ab8327149a0a92006c0ad032e010c586800b057a23840048b0f097212cc25b8255001a020425d8813048e02140ba801d127a1df413540438022065400a834d09ae010c40989cd0cce11fc1c84043808601b403e4047832e011c1238ad108fe0d6c3518086808f20ac0cb846d08fe0d6c3518046810f030c4158b0f0e3222e405288c10d56039c1f340719a6a0122036c00b09aa008c0ad80aa809f2c340984037937629444098aa3030a005406d804f006d017e0018031161a0cf4154861b0915016e03d8b110002002458785d700f62c4438c8b1311c2052c586800b026a000c26a80ad0102016408f4011937626b40eb400d89aa003c0cd8073057a01b2004c073001a01ec588800100122b6c0f78b12801b0dec0da400980e602c458684f705c2002402d81ff042a119c0388b0d09ee119c03980b116262384043882b05c2002402d81ff042a004430d82550426042c025821d00be040c11e864d001901c611480890e5e01c423b84a280e3135410a80730496027c59e862a80bf01cc06e80d7027a09d4127405b807a01ca018c031081e2c32018c0311619007e56d8165032606dc00f4041833e02ec2b640318006002c15e819701262c54018816308fe13540ea80910132010412a80f900b50106049809900b207f2018c093162a01c45878003012e26044ba89850132023c0458031012a0cf4589805f0c3e010202fc1970e720a4402f82f90d560e4436a409580e22c3c0498b15012e0264045808f130a25d44c08b131026026a020c20908ad00c60388b0f01262c5404b897b0132023c4c28975130202740018b150116065c1df8095097e00c40fd8b13008212f204ac003162a065c04a85a302ea1b5423f8390813b2c4c58a808b1026026e0cb82ed0b22082408e84690152298c41586ab0c01022e0cb83c904aa09ec2d1846902ea022a04cc0ad0005023e04786c8812f025c46e8b12812f025c0f78b12812f025c0018609130e03040498b15032e12fc0188b13008207ec17683bf01f5025e3098615095e01c45878003015a25f40498b15032e043c0a086ad04aa02544158601144a298c1788b13130e25dc4be881306aa12a40b084f2812b135c233807710560312049c0930c2a184c0388b0f00021c640b3409395b607bc5894071962601c410a8b1515b6085c0f781650c2a059a038c093069e0f241a6807103f2025458940718006002c15e807102c611fc35382fd00ee09da04ac4a515b6064c0e0409388fe128a038c0730512010c58a809115b60d5c3918b13036e01c2048c47f02c610cc298408f80b22c32045ca630da90106020803f0571022626584ef0989021e1a384ec810b0e3c2758641075901ee00180af161900261ff84f50011002e005807280cb392c03240798332063c1b18d6d016501a6058810480cb38dc20d806480531354014404388da010c164400b80d2002c5884003961a000c19e814680e72c342568002807b01a4588800b161900ce36f803d0a7600cc7a182d503d501c64c788f30b8203aa032c54304621ca40fb851b00c901a60348b0c80c71c44031406d88fe058c2238530805b20ac0068573005901a60d4800b013901962f186b51d4a166c11980458dbe111401a81eb02d600f402280650a75005e30c801700c5019e2f18635007901961888f1480c70d7c030c3130446071202dc00f0245015e6c18b0f05ee0662015c35d0055012658680e302fd01167a48586807b3d1c2c3403b9e9e056201acf4f02e500ce7a783f4805f0b2c0d0402b83b6108a00fc01f1629009601a802e803703941054013929a26a44cd83248007000c0098b0d08fe135c25140139612004c0018b15162608444d0841708fe08ec11c842880272c34001801309ae065c2a84013800600bc10b85e51625001658a801b06ed000e0098025005600140018b090c062c54303825f0e1a183c58940258006004c0158005004a2c4a015c013000600845894025962a2384012838080432c544e68aa311c2072a00dcbd506e5004e58880c90091000e015801b007a000c56d8b09132a260458985bb00660fa413740038042006c5868145000629f4415847f032e0d6c039400380062c340094003961200ac586803d028a000c00d8021161e1c0406885230bae1e3c3c9825b02a22c340a28f2900420e9c763807500f20b7c01d402596121efc272801c804300ac01e8b090f7e00840128021000200f2012cb09162601942dd89a1013100865868013007a00ac589814d161226842dd87bf161a0dc40308e871c6e360464b816d00562c3c1b18199161a34d402281b1019e105400d803d06e208c4725841b05961c04584805b0c121e4c3d385ff1d8e36b465686d303ee00845868130804313fc02b816f067208042e680211e9e3a740124061894e0264120805708fe065c05a80a30d46000c415835b0dde22d411b886303d1016e584802b0421015e5898253134216ec278812500c2062a01ec519161900ce23f855108e20f241d083fa80372c2401580630f7e00f402d8b0d032e00cc00d8003000220ac033805902f2126c09a837b06b60544146855d06de015a033cb090056018c01e8b0d00b6000c0cb847f06b61a8c29788c300c9015e33481950b85006e019801b161900ce01e8b0f00ce20ac019807500f21aac16b835b0d2e) (ReplayFast.packedGroup 5 0x32b407180471b5a0a9c20d81451e52058c23f82bd05fa35b40598ec70d8a017c18686d3029200bc01d403180e6065c23f8163057a0fac19e8031007e151402b806909260c2c01c835880c732b469a804880bf32b469a804880472c4c22a8b0e803f007c58940038006008a004c0030011009e0018026803f000c00f405d80060192022c0030089001600180048033000c00c402180060082019c003006500c6001803080b7000c2f2401d8006007202bc0030a990156001831e802b000c00a40538006100a027c00304d900460018010801b000c006402b80060dca003c007162500960158024809b0794584403b80a20002016cd35009234845868d350a7e018a001c0031619008e03980090162177c23884dd03fe20ac0298023137601741a583f901da0404081402388e21374039802303be2c32011c47103fe0b3c09d813d059a2c32004c5df014211c4531800900462c3424b802c806f0d7419f403582c60af42f985a4805f0d7407840079d0e001a014c30100e500967448e9d005d003e0058b0c800310040004003800600d4005803b0c36135402a80ad057a11fc0b1835b00520bf412a800f004a0244091403589ae128c23f4001887e0002014c00b000600a402c86c9023e10ac313400180ce0002009c07500de004a000c001006e00d2020c34f0081011e03c8056800300040f540439a6a2c340058d6d037500f601e8072800305ac000815280770004137401f803e2c52016c02d162900de000803a8033006458a403380d62c52018c8e11629009e4708b14804706dc58a401d8b162c5200ac285162900465688b14801b2b5c58a400993b22c52003c6b51d3a0d74357400180022c343a4400180f62c445868009161e2c4c470804f008e2c4c4708009161e013c026807b0006017c15580b116222c344dd800d136e26a44dd8b1306ba3a74743805f0462392c03d8dad1c6e00245878d8111c2013c0268cad01c601e4153841b0e522c340058d6d01662c44001805b00620b94038830d0da607dc28d8ec70bc608cc28380011e520aac05881bd002212e4259837b0c36001c4dd800b109a119c0a081210562229c443807f090229440ad8685085e008c0ba8026800f11a42c6836b07a6123424a83ed07c2001c143843f0c32150c35a8ea50b3600cc78a8813037227342028666802301ec588804f00be00c4172805b09862c4c0de89b7135226ec7638e9d06ba3a1c6d68009161a002c6b688e1161e013465680e30166000c038830d0da607dc28d85e31b02141c1188e4b1c6e01e4153841b0e523ca415580b1006e00440ca80151e2a0d341a784d7080201b42fa843f0066)) (q (ReplayFast.packedGroup 4 0x2e01e8d6c800f2c341a380e08003001c01780370001001e7638073000a007c58884c9161900160398007000a2c3405e8058800f2c34039804b008100165898b11000a2c3c027805a800b01cc6c080051a42167c0238b111b5a3c545868043030e05140cb830d1e521b4c10282bd072e38dc0e4800d003201cc586800b057a065c1cb8e371c9618941188d6d1622007c7638dad195a00b42a1839d004a10047258e370a8608c4588801f1d8e3a1c10380510bc6001c022400d961a0d1c0704005804632b46c08b0d001635b400285071a6a0122002cb0d001635b401c80231b5a18642c28259026601840078039161a36b430c8b0f1b32365c3b68b1116260cb4002800d0022013c014814505e6158c01889a10366004c5908a5f0536101442586ad0029003e69a804c800b00e45898023161e36b46c0800f00c635b42838619002e2c34588804f00aa001400e8d35162201343e180330312181c029401d8d961b3400e802b09d600a4048828a800b009c0024039807a2c345898b11161e013c01c802700ad00e66c08023195a038c0238dad161e2c44027801f162600c471b82a70462051479487491ada02cc7438ec70072176c2c283b51d3a1b4c02e403980e63c545878b11009e007c0118b13006208c474387491c9638dc2a186b51b02) (q (ReplayFast.packedGroup 2 0x4039800509922c32000cb0d00023ca40a24001801601cc0028b13001a00a40cb847f10563a1c6d68f15000e000c0048545195a0d6c35180b105c2038c04680b30d8a017c0004007800a00f4039847f09ee00d403b8467094500060058b13000e020c00d86d303ee0002006c073000a2c4410782831619) (ReplayFast.packedGroup 0 0x22c4c010800c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4004800080a000000040000000000004000824085000000020200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4004800080a000000040000000000004000824085000000020200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4004800080a000000040000000000004000824085000000020200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 84, 86, 91, 98, 101, 107, 122, 174, 205, 207, 215, 231, 234, 246] 0x4004800080a000000040000000000004000824085000000020200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
