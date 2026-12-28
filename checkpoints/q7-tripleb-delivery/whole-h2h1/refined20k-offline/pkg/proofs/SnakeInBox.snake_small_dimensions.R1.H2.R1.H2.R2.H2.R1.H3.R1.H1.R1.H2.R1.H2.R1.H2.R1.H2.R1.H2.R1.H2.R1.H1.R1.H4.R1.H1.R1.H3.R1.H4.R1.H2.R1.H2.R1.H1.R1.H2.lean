import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631c61883)) (.fork (leaf 0xe619431823) (leaf 0xce595242))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x107145) (leaf 0x14227c1081f)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14624c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4568a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbf57723a)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1111c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1121dd)) (.fork (leaf 0xea1cc32855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2b44688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb6565234)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x102a03) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12222408809)) (.fork (leaf 0x17a2b44682d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa25449815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc6d8623e)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca31461845)) (.fork (leaf 0xe61ac31823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722844c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2bc5388f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x138840))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x13625449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc357f23c)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca19422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235462855)) (.fork (leaf 0x10716d) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e478881)) (.fork (leaf 0x1d22c454889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba56d236)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a23346584d)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39471865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da394668c5)) (.fork (leaf 0x16a2cc52835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b899)) (.fork (leaf 0xf61dc39853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x420740c815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xca58d240)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca324628c3)) (.fork (leaf 0xe619c31843) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10c177) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10a13f) (leaf 0x73066)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0xda19426845)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1942682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2444788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb8569236)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3d877) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c23646b899)) (.fork (leaf 0xf61d439853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc8589310)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca354668c5)) (.fork (leaf 0xea19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15626c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021c437831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1161e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc4d82302)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x114a27)) (.fork (leaf 0x13e25c4781f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21bc3382f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x85)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e27c4780f) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbd5732e4)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x121812)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c632c61883)) (.fork (leaf 0xd619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x15a29416825)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da394628a5)) (.fork (leaf 0x18628c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac728e3)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846e8a1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b454831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10113f) (leaf 0x6704e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc05792f0)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1181dd)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c63867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea15429845) (leaf 0x11b806)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629c51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43d86d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc758730c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19431825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22e44c889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13623445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb355f2bc)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c48821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021c43786d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x16625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc3d802fe)) (leaf 0x1171bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae33c63847)) (.fork (leaf 0xde1a433863) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0xea1942a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba35462895)) (.fork (leaf 0xe21bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x20238460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2e45a835) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc31853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc5588f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce19431843) (leaf 0xcb58f240)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xee19c1b827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d236464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e434839) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c456831) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde19c2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11e88c)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a452889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de39c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb956b236)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d638c6586b)) (.fork (leaf 0x117195) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x120890)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xea1b434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1b43582d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc53827) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x101153) (leaf 0xb5563234)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a1) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c45682d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11f88e)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1151c7)) (.fork (leaf 0xde19c31827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc48831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x87)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3a472865)) (.fork (leaf 0x14622c41803) (leaf 0x118629450))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcd593242)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xced96242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13225c4a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda19416825)) (.fork (leaf 0x1622bc4782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x18624c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1d239c728e3)) (.fork (leaf 0x16e29c4b837) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x5b036)) (.fork (leaf 0x1d62b4558a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbfd782ee)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1141dd)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43284d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb6d66234)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc59893) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f45682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10815f) (leaf 0xc758723e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xea1b432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x108a0f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239454869)) (.fork (leaf 0x16625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc357f2fc)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbbd702de)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0x10a169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2e45a895) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcad8e240)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f899) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b448831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x79072)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11e80c)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4d88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc56891) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc78881)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15e27c4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb8d6a236)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda1341680d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d638c658ab)) (.fork (leaf 0x115195) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x120810)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca35462845)) (.fork (leaf 0x1ca19431825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1de3a473867)) (.fork (leaf 0x19626c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xb4d62234)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32849) (leaf 0x12781e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c436869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c45682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11f80e)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1be27c4781f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c457891) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61b43584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17a2d44a835) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x121892)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1941a825)) (.fork (leaf 0x17e2bc558a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61ec35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1161a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39462865)) (.fork (leaf 0x13224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8a1)) (.fork (leaf 0x106a0b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10613f) (leaf 0x6a054)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc0d7a2f2)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba15426845)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234448851)) (.fork (leaf 0xfa1b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de39c718c7)) (.fork (leaf 0x11318d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb7d68236)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc7d8830e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0x123816))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021c437851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1101e9)) (.fork (leaf 0x16626c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xc4581300)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1a433827) (leaf 0x12589a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c457891) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17a2d452895) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xcbd9031e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23a472869)) (.fork (leaf 0x12e25449883) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c)) (leaf 0x3783f0600bd1742d04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a855)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f460881)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb9d6c236)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2d459835) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde13c1780f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10f1c5)) (.fork (leaf 0xda1a432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233c66851)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0x103153) (leaf 0xb5d64234)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x17a2b45282d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xc658523e)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11d88a)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d2394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1be36c678cb)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x102145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2c45782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcdd94242)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b121f5cac7117a07944604091957e0f3c04880da87d30e641cb827e87cf0dc41bb829287c73dcc7c142e385c636aa1eec2e31b510f661718da6876f0b8c6d243b385c6368a166c2cd19790eb61668cba87530b3465c43a5859a32da1d1c2cd19690b4e1698cae87270b4c656438f85a632aa1c6c2d319510e161698ca685af0b5c648438385ae323a1c0c2d719190dfe16b8c8a86f70b5c644436f85ee30c21b0c2f7185d0d7e17b8c2c86b70bdc615435985b2303a16fc2df17fd0d5e16f8bfc85c30b845f8430185c22fba16acbe106020b545e9434d86022f3a19bcabd10710cbe55c85a485fb2adc17e413f956e04fa04ecabb0139016655d8058865b24245bf890a863f2b2453e883313610c764978906863718843de4319957e011c06d43178d221c8218ac7270cf61bb2189c0070f921eb43fe43118ca2194c56b430f855a177c2ec43059b8220dc6e142e39b3e00046d042dd810601ea16dc96b12da0a0a01ec341007a0d2216bcc850572321a169cca3194a055634f815515910b4665f8cc1059f1afc56042cd99620b0c65940e781ce316a005c00b18d6316c167800b05d20bdc63582cd184230c4621800b18da312c62a42cf986a2bfc61b42cd98b6305c57c8c1880170c1416882f718660ba461282e3182a0b7c60282dd059e0b4c16b82db059a002c7c08f7f1729002e0058ba2859b0b345d842db85b62eea16bc2d717910b4e1698bd8859f0b3c5f442dd85ba2fda168c2f705d20b6416f82e1188e312461b8c311842308c60c8c1117fe2fc418782d505a22f445e98bcd178205b45df430f97c218bc5ee430598963162180c301177a0aa45df430185a22f0217bcc27058230a2174c2d905c6304a16cc2e905ee0b6416a82d117c62f945ee8bd117a62f345e0816b177d0bde1708bf285d30b7c60042e385c60b8416e8bf485c70b7c60142e197d6000c5f642df97f20ab45fd42dd859e0b645f342cf85a60b3c5eb42d385ae0b4c5e342d785b60b5c5dc42db85b60b747bf8f7d17250b760058ba085b70b345d742d9859e0b545ea42cf85a60b3c5e242d385ae0b4c5db42d785ae0b647be8f7b17210b660058b9e85af0b345d642d5859e0b445e142cf85a60b3c5da42d385a60b547bd8f79171d0b560058b9c85a70b345d542d1859e2ecc16882d31eee3dd45c542d380162e62168c2cd174d0b3e16782d11ef23ddc5c642d180162e6a167cba9059b2aec5d2400b956e2e5a004c0091686002a165c0091682002a164c009167e002a163c009167a002a162c009166a002a003c009164a002a002c00515ce001a161c00515ca001a160c00515c6001a001c00515c2001a000c00115be000a15cc00115ba000a156c00115b6000a154c00115b2000a14bcabd15722b4a149cabb156e2b42141cab9157a2b3a13fcab715762b3213ac00b15660022137c00b15620022134c00b155e0022133c00b155a0022132c00b15560022131caa50015088e550800a84432a7c005421b952a002a107ca3d0015083651d800a83e3251c00541ef928a002a0f6c943001507ae426800683d3212c00341e79092001a0f2c847000d077e422800683bb210c00341db9082001a0ecc83f000d075e400800283a71fec00541cd8ff2002a0e3c7f700150716358800683871ab400341c18d52001a0dfc6a7000d06ee351800683731a8400341b78cd6000a0dac669000506ce33380028363199400141af8cc2000a0d6c65f000506ae30a80068353184c00341a78c1e001a0d2c60d000d068e305800683431824003419f8c0a001a0cec603000d066e2eb80028333175400141978ba6000a0cac5cd000d060e2e5800683031724003417f8b8e001a0bec5c5000d05ee2e1800682f3170400341778b7e001a0bac5bd000d05ce2dd800682e3166c001416f8b32000a0b6c595000505ae2c9800282d3001c2c8800482cf001c2c7800482cb001c2c6800482c7001c2c5800482c3001c2c4800482bf001c2c3800482bb000c2c2800082b7000c2c1800082b3000c2c0800082af000c2bf80008287000c2be8000827b000c2bd8000827715dc00441378ada0022099c569001104c62b28008825f158c004412b8a9e0022093c54d0011049626e80088247136c004412189aa002208fc3e70011040e18f800482030c7400240fb86360012079c319000903be18b800481db0c5400240eb86260012070c3110009033e1878004819b0b8c00040c985be000205bc2dd000102d616d800081670b6400040b185ae0002057c2d3001102b61688008815705b400240a982ce0012053c165000902960b080048137057c002409382b6001203fc127000101e6092800080ef048c0004075816e0012039c0b5000901c6059800480db02c4002406b815e0012034c0ad0009019e055800480cb02a40024063814e0012030c0790001017e03b800080bb01d4000405580e60002022c0710001010e0368004807f01ac002403d80ce001201cc065000900de031800480670184002403180ba0012017c033000100b60178000805700b4000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x313c1708c350c4630da060c35f18b61d9455f8c4b189e0b8461a80c1186d1e260f982b105451e1e73285d51ccd1e161858309093e2b223c1c90716f6242a3bcccf30e5e33d228ec2b50b72074439143fd87fa09fa019c0430066147218bc727062d1dd621d81bb0e560a5a3b4c8f911fe2b5a381c70317bd0d7e1af8c628de31bc47a347678de23d123b2c35f18c91b8e3718c0a8db71b6c60d474d943227ea1c3c25d04b60a4c17a838706911d167908f230e8a133c564474984562c1c1174747899612dc56a47459e4228a479143799c2a0de470b47439a8a1e746a347419cca239c733473f9b0a0ad46c1473b9aa635546a28d471a722c8c69847399c2a227c70b4737957e036c57d80d88e37246c48b832506811c4e5418a7d15920c24229470b82a61142384c34915d20d12383c255049a114403386508daf111448546c791c6237c56b4447888e2b2a2f2c5e50d872afc0718ae901bd1a0e12c82548b3b1b0c36382828b1717fc31e44b58b162b2a226c69b0e310f0e51384b486d30b3411643618786239c56343598b6e16e417bc36915890ba636a86d705050b662268ac885af0aa42ce42d38da21b2c14142cd8d062b02005c7070e120b3416982df19420b5c1b0835900160b6417482f7190231bc6418c3518961c2c61a8c6f180e032c55f470b981e308c3858c3718e218a460c470b9862307c6178c4518aa039c633435986b230fc6258c5286c3312c1b08c5518d2002c641470985a2332a383ccdd19990e0e1688cc885bf0e0c383835f18d20b7c1b08c568e0f31fc1af8c6318b631f46388b0118dd0d7e16f8c4b18a50b8616a8c3a85bf0b541ac8c4085ab0d7c383870905be0b8438182d48e131b8c60647078db63072381cbdd0b722f6a380cd91000e364a37ecdcf000a374237dcddd10da377a37acea1126a3a7a379cac11e2e285478c46f19e860e247a046e99ec60b2c7b2436f9ed600247b6436186b231141b786db05d230821acc3610dd21b8c1ac46e98db6307a371cc07157e023c60443058dc6370c6e08305061a2b22371cac51b8220d46e146e184ba08ac0438abe8dbf0a0c42f89068dbb2b2c2b28a4c8db7305c3008c188d9b0a5c16082928d7f205c46246b38d221c7a358c1df03b22622357c9fb170227d2356c94110791aae0aa86010f060932354c853141227e2353cef508ca3bda0cac71d0376065414b46a5931e2dcc4c846a3834206a431f41bb8e3206ec38e46a1872a0e2c149460b8296182a34fca4d15951a764fa8b6513f914362868aca8d271884343c7e50c791a1656283e70526012c273467f959629f44af8a4c8cd725544ab82828a4f1ba4560438994ca149c565438784b2096c12f8293070e0e2456a466983ea07dc13f466794c2253452a46658926126c56a46639066236a330c43505260104072465f8a5a097c115465d82a209321c4c49307120d2232dc1f700f5194e43088670505194622d845d052518ee0f781d304462b5a31cc0c3018a09fa319c411081e09fa30acac5127e0db2095c0050256049c1904613958e23045b988c28c2319040cf863c8c1f0f9c1a1460d917a2b1a305c25b04a9094e12682530136182612e82928c0f3bd44e38ef68c0b23f448082968c07282442b89f48be738ec4578e3c8bd71d243a68ad68bd3215414145d78e422d1c38f45d591ea23bc14b45d392c62584141436786ce2b122dec9390b79174667c8d0e8b9f35141308d468b9b1adc25a45cb91b62d3446a45c9918a2b1a2e3c3f90a29171646d8b4f11b1170e0ef82968b831b042dfc6770cd916f63f98aa88b7706740d186428b673cac1638f2c8b532c7414c4545834215122d2c83314fa234a2cfc297102623122cdc9330949166671b8e4c8b2f3ab41628eae8b2b28bc4ff45919e9a16422c9cb330a1d0b261648f568b230b247aa458f938226fc56b458d87e615ca2c5c5111636141a2c4c9b71591161e3218b470c89161653c87e91551160e36289fa8b032b1425f83688aff19f414b457d958a131c1b4457b8a4a07e42864577904e23622bac7570cd915ce565853f0a2915c653e84a509b2069c14b456f8d721f6439487208adb1ca43968ad688bf3bd422f8ef68ad723c456b42c99ea20b247a945698eda1dac14145658ed21d9c141409f8d8a27ea00cc019013d158e42885028aa31af44ff454f906e2b222a6c1a9052d152e56086e716be1b922a4ca7314f62b5a28acacb03f214522a2c1eb052d14760a984c103a9145e40c8a611315110e2218ac68a2b148c2874503925e243a275ca0f0d7a28bc42989f689cf2b141b58b2b06cd139642c89f686d70dac56244e385921542270c2b7054113762858aca89b70c9c191827e89b3234c0ee88d689af0ae43ae86750cd913560a9844889932b2c3ae84c394ce293a0a3c14704ad12f63a08747088112ee0ff829c896b1a5c38c44b3857219d4361866c895b07cc15044ab905e234a254c2a116420a6a252c8d916ee235a24fca7d11a5127652f8a17154512663e487cb15ad124655f808d01bd11fe4b38969050511ce53e8aca88e3100c223c53f0a0d11064708440888b24644898ad688870fac460844191ca0a5a21fc53f0132093221ec69712d219b221dc72316b61c7221bcacb0a0e01741264435820a041c149443394e2299c287442584ae2c3412943ed9122) (ReplayFast.packedGroup 6 0x20b67678ee487b33b0474a83d8904739ac73f48219c82396a40ace411ca9204670d8e2e901737bc70247019bde382a37dc7010df5201e6a58d5e8feb352c6b243df87be34d23eacd1f1a691f4668f8d3a87470e8c687473f99a633aa168c2d119c91bf66698ce48deb1bcc77d88451dc51bce37988451dcd1bce37a86f310863b0a37ac6f51da11bce37983d910823a5a379c6f1107e3a02378c3b3107a39b21d9c38f1072395a1c7c38f106e390a1c7c35b106238c21adc3050e7e3872182c3050dfa381a182c30506b60e3c1d98db4860b0c146f8435b8dd20d6c4168d748dd31b344118d608d9b17b440a8d4c8bdb0f7c4088d3687bf0f7c4058d2087bf0e8c4038d1087470e141d18cfa870b0b441c28ce685bb0ab400983e905b90b461bd82d119a90e5649f83de80f70ab40618083041201ea1c5c395114222941c586cc8aeb1b244a882b90d2e19e42ba45c1857225743b585c08b4f1fd43ea45618fea17b22a3ca390b4d134e549882089632a744eb43e595361f4202dc3e500b50d3626984b08143151c05042ff8ac20bfa16ac2d518be0d343798c7686f70b541bd86e918c116ce2d986f09097212c378484f8b66213a457c84b109d229e7798f06913f3bc4783489d9de63c1244ccef11e0922567648edc91273b2476d48919d161b6a447ce611cf122367318e769117398473b48879c6e393a442ce111c4d22067098e2690ef384c7144875876e37ea171cd6b05c521be6b682e290cf350c6ab485d9a82355a42bcd431ab10eb668b8d2a8017002c68342d5875a0b5461e43ad987231421b7cf5b06dd0e4e7ac836e87073d6c7af43579eb23d7a060c0c119dd002e060800b19e10b7e1ab8cd68183215c1c183ad0726030416f8c9e90af0d5c66d485386ae33621b7cf5d06dd0b267a782c88de33cfc378484f9e7a1bc23b3cf3b0ecd213679c87668b673c542d9484b9e2616ca381cf110e05212678787028dc73c3437148479e161b8a422cecd0deb210c75f46db9d3a1b6a1eece9b07b9165e74c85970dea3a9a2cbc5971d69210e42088431d261bd475148438b2e3ac2420ce7d107f39a441ece53107338fc41bce2d1063386439fce030dfb0c146f643b79b7a0eda1d4cdbb07510e966db83a48df736cc1c7430587661bec37e8db1060a371237ec6fd1ba51bee37d8de085c735fc171438d9af60e321bfcd7706fd1c066b9835a876720b41d987011ae21cfc6c347018e023652416cd5d1047352440acd3310233474405cd0d100f33dc1d1cce3070b0b44668437b98ea0d32168c6f305a20e8c1c28c9718e60dea168c2d119851bce62e86e998723132180cbcd06010f8e5e5830086df0f8c1b786e91ed10dbe1b78f7087c70f8c37986e91ecd1bce1b78f6e8b6716cc79486f31e3d16ce2d98f328e071c0c79386f31e391c0e2d98f308dc71b8c79286f31e351b8e2d98f2e8db71b6c37a8eaa8db7165c75c43dd87ba1bd475443dd8b2e3ada1ecc3d90dea3a921ecc5971d650ede1db83d9060a37321ecc6fd1bb50ede37d8de887530ea41db83051b950ede37e8dd887531bec6f343a5874a0ea41828dc887531bf46eb43a58df637921c7c38f074a0c146e343a58dfa37521c7c6fb1bc50b8e171838f0e7e363a1c7c7011b390e361ee838d0e7e36321c6c7011b350dfe1ec837f0e7e362a1bfc7011b310d6e1db835b0e7e36221adc7011b2d0d5e1ab83a90182326c1c7435785a2331a1a6c34d074a0e341bf8c98869b0b44662430186b61b6c371835706020d343814805808e2afa32dc95d0cf21d7433641879d223a3c0c38e8f07a23a420c3c91b158d026615680990cb504a615c8187029a04a21ebc3cf158e0f5c46045d9855a17742ec45e1855a17842ec46b38e4e1aca401c2ad010201ea400c6af13f6133c56240bb855a02ec04c807a8cbb2a0453e8a830cba2b222dfc2b90b7d1ffe156865a8ccf199c56542e580020bbc1fa82e48ffb0ae40c2814f025100260048aa88b7b00242de47fb94fa2b2454184d48b0b00242c24315862a2b0226fcacb14c6256c527443d857210f2238c47115950df625b82c708c20df426f47f992122d44487451185322c4414e450b95961444590850a81730b0405c450f8a1e2b2a283c50715951fde2888aca8893112456447f1800e1ff2377c6ef15810ec61d88ac68fdf000440347dd858e28fa3ebc9b315911f4e4dd8ac88f8b26d456447bf93622b223dcc9b915911ed64458ac48acf0b2c2b340df81be2afa30bc2c10c2d1eb64618ac68f5722fc563409d8c0202723d4c00105c91e9e4608ac6858b0b144a447a5912a2b123d1c88d15891e864478ac48f3f0ae409443af875e2b1a1dac3b5158d0ee61dc8ac687df0b141f746b585861ad23cec2ad00f5036606c8abe81c7038c55f40db81b62afa06ec0dd157d00d6154803486430014190444b88962b22229c453159111462288ac8889f113c564479b858e137a037c00300dd19b615c866c86cb0d9456246eb8dd62b02372c6e515811bb63768ac08dcf1b9c560479585962a8a1b6c36d15890d8e1b18ac48f230024554478f949a2b2a3c6ca5515951e2e5288aca8ecb293c56545098a122b2a2bcc2ad0bb1119e0048578870311842338ad486bf2b0435e8a0f0dd50b865098389131503061c080c118f231ec6388c6f18962afc0868c5b18be))) (q (ReplayFast.packedGroup 6 0x157c3b24835959622fc20888350c6522fe56585250a1e1fdc10183e8906b0fa445f430d906a0c34562437b85aa0dec0868c5a92c30cfc5978346914f14941d8489b926e188448343ed958a288444d83ec87470f8c77788a7159e2582168c74519c22afc50b8c4b05a2174454983a2935b0f8c4d6484b87c6212a379c187153a0c0418587450de522460c3889087b32a740c383d8906f0f8c41b484787c6211a2cbc1870b2d214e3a288528df70c2c37d43a586160e921d4c30b075121d6185887485bf1d1416f40c18e8a03021c7c30106161d141c78e54860b1d14185830106090f7e3a2830107bd17b63a283010bd90ece180830b0e8a0eca1adc3010e8a0c2c1ad8e2e965b0c043a282d08dd31d1418086e88d9b0c043a286cd1abd0e163a2830107090dee3a2830106f50b563a2830105a90eb600583ac915f0f8c45745b387c616ca427c3e3109d1c0e1f1870290930f8c4244895953a2252449ca9d11250f760c383dc8db7061c74686da964b2a747624b1b953a3b1a58ac1510f3d2c3e15884ac9617186c4834189830a062413f4b0995922c1e0a98254960b06440c9827e9607173c6a94b019402281c56b47af8f621ebc14b4aff90c62b1257dcab107de2b5257cc7e50d9e1ef2579c7ab16de1e9a578c0ef05252bae01d80da95cf00ec47a4ae5958a16dc51987b495c7351413e8d4695c30ddc0208346900320044fd8a2715912b7e563808d0a6a0eba56ec2cd0d0208ba56dc7e50e452b664a688c713212b4e4218a9f05052b460c582af053d2b3e7808f030c0e3b847744acd902e0a5a561cef513a63bda55ec2b1017e0a7255dc3010e8a0e143bc85d0956f254c3c64ab587a22432559c34315630dcc1ba8ad4955f0f9c183836c955b0234047860c9557245c4844aa9810e09741174aa7855e0a8254dc2c9109a164454d4aa58a4607fc1164aa3938e11bc5644aa1811a2afa54fca611533203c4c5400b8e8a333454c800a953b3aec2068ebc8e8b324c1668c9487c71d145628a2f1e450c06180880507c52a6e7b0836e95330b7c06047ad8f5a2b1a2fcc61b0bf215e254bc06500c6037a54ac4bf091d23ee30f85b111f52a4e3bc8cce952312fc22441e983b607a446c41e583ca076446c49d393a6274414b4a8f831606344fa4a8787a21fe2541c28305a60b5e30f85b105ad134626884c113f90436638810d18dd29fe406898a94eb186c30f828294e3254c52b417795820a0c2ce867502f905b60bb81810c7d05ae0b6816b0c79251632181750c79077e0ef894494cb2b1451785b705a6065252fca0f0aa1294e5608a130d02152a528cac5145e16dc3da431595821af418a497d85060b4c344897c949f0c243d4464d8c9a192c56b499d83462672526ca7d13bd19ee29f8512862b2b04393867b062a2d143774979812a25e24bbc727052d0686469897711b6068414b4a3f950228f62ff88d28347068c0ce863e94773ba477e4a39894e14bc2b342d598960b5251ac42908a128a602380da943311b41494a1787c6011c1804a039c3e27e66f98e0893c73bd44e98ef6806f037c01b80da93bf11042e584a5105217d414b49db8bf60a0a4bec2db12f9275e34887b9038a1c824e6cac905b22cac22849bb91ca17d446b49b99da63ba24dbc5270dd526d668d8d229367148c28946059cca181473342098b92069c3064207840e082413f49b183f607f413f43ed958a1e845ba83ec935b2b24770845f11323bb47808960935729f42a18ac8929f11644a749a991b6068446949a7808e0372337c66f0cd9267e34d8a27089a05dc390499d8d461e9a4c2cc7118de2606089811905251e6e336828283c7078c3cd497d850619c4336497b9cba39ca4bcc07d0f390c2e6d682fb1b5d05ee18587a882e705ec0b9863e928f2b04293894692ef2b1441388db03d21e924b7c96f0882235a4b7cb4f0bee25020bec6e702fa1bb24b3c59d13e9149e5a9852692cb0d841494961915e2124164884d06ae16441c94959945a1e424a7c45715a91e663cc82969287250c56449499a4634e24a3c6eb059e12a24a2c1eb11b115362ff88d709b21534321494388ae12e42284935927624d24a0c441052e209c46d49358bfe16dc31e41c39316070c4c948138eea2b02323c647169a19022cfcac7088611042f1859e8f5b110414b88130f5924b62fa864292532b2c0ff89278a4a1422480c5fb0af123fe3698298854f0a9c254481b854a0a7217dc81b05f62b1a47ec7c3023b1ae43de411b823a046c56a47f1855e0a8a0cac7b50f42076c0ca41ab835206ac3f848fb8b420b5a47cc3f707ea09fa206c96f159610344b28ac891ef0ad4300863c91eb0d0c594834691e300f450a8ac091df1b042df449d958e206424e41e79322079c4c548ed929e254414148cd8f861b143de48cb84fe19a409448c79386271414b48c58bde1762461ca630ec90ff629283890ec90fee3628a0b13fd0afe1fd83fc85570aac15f8ad491830bb43d448bf95961494102850c8af715ec565414d829a1e7a205c40b081209fa45ec08d07611ffe04087fe91672b2c53089530ec9063e01d818f0069211630c85789087256c4ae8282908320ac3f7483f90d6241a1e8c91b07a22b1a24ecac7122e1832165c91d05961f2c24e483d957e038c57980dc9073022406f48379df21b8a418cecf1dd5) (q (ReplayFast.packedGroup 6 0x22e445a8ae104520a4c328846d16e530e64358c3898a3216448b87f8989f2b242248c4d988a2c6a187c75f061d31260aa825095fb1b4c57e4c4784b6052c57b4c45897e2002576cac506da2bb417b4c438eba1d7c1414c3f800230fc2b28b23187130fe5408c3f14e1310655f810517b52e2e1ea8b8a987f0e5c5308ac6987b21645554c2d985a2b2261dc8ab14ad140e43185029873187c6074c3381a603441a34c31946e11d44fd4c2f90c60c72616c4cd09a930ae12e808717c52c6e5058ac092cf2b2c4a9896681832c6c0608b1719d103060608d00962f33cc67a8b1719c11e6e421879a985326245c1898a984f193c32a8296984b066c0da8282880f07d42038b14844f2c641134c2392a60ff2610c5ff12891356564853f09a92dc65138a0913fd249e56583e9124d2d8e4c68b711321171e2e38aca8c33186430e828285b3254c2b48a568173004c0078ac9081614fc0a882d881170a4c304808b00c701a40368063017127f64fe8b6313e516a615a85b70e390a6e2d4829a983f2b1c48d87a6983b188c483444d8b6e11323f8c1f30fe1306e517855091d318e414c456b91d215aa392ca2712ee1af43924c1995821c9c33e86ec982f2b2434d8a270f7d305604682289827110414b882911b52b6652c8ad6889b1fac2264acd94c2231c56c8b690cfa2b3257ac22d045f2bd41174c118712264a607c933120d30362998566964721a4435856495fb0a6457e829e92cf29845b648679416259a42bc86710ae35146a38d3d1a622c8a605c86b13e92fc60ff82a2979b082c55e45cd946617325b6cacb0eca2db43c64aa783162a9a5cdc1350ff92ace0c181790c8922563328ab2912721645e647078e0e2b22448c89111291b6e36d8894874b1b6c449437f86fe0e9258dc0c11a05225658d88948b2f2c6c76c43b78b2e39ac74243a987520c2c1db8dfc967b0ea46fc4b25875237da2cbc59716490f7674483dc946f133c5138ac8899f133c51b8ac4949f19ac5f84015802a293a4ebc9d715912c262ef8b3e905f056c41748bd958e14d445e4009945a0022579c53f167923ee5408a7d13562c2235dc6bb11f52ade55b8aca91ff1b3c47f4ab98eb2177c422418f8656063a385cac90a7e1c2a16ec00d05b91ebe2048b9a8d4f3bd477b86a70f5d28e65798ac68bb71d4c2ed85f10af11b061e68a388ceb1d5c33a86c10cd917be3ac85ef0bb621122f3c08f1572179a17ec2fb05f9207617d8ab910391cfe429873e907320e455f4c098ebe1d74603c86b10d20a0a602ca7d0f19300e25384a315a93006202840704fd2ffe3ad876497fb18cc3d44bfb94c22b2a5fcce8707b92fde2a1878c89932b2c4b684c897eb16dc38c4bf38bf6129201ac05300692fc614182d30d2a1d445dd4bef959621ac16d878e949f102c5274bed92a629843c64bbb8cf219b2417c157105e2eea532cac514a220ac5324beb8e561c7a536c2b108491e56536879497d306040ba872297cf20a44cf829697cb0b6c5b7466f8d1219ba33dc20b0cf52f8e0ff822a96df299c3aa8b6e97c30ffc200827e97bf19ac34e4bdd9122224a27ec60715910f1e1e38741158d13a627e84e9157e021c115825c80c7018c033822a97b72afc04386c297b3252c51283fa97af39bc5eacb251d06165a5e9c9cb1ded17ae67985eb19e901b6036807504552f4605b827e80d301a4038822a979f008c00d82b104a525de3958976979b21b4431834915622b125e5c7630ec20a0a5e4c8b71176262a5e3c1c5052d0f1e73283c71ccd2f160118021130a2afa5e1c863126e241a5e0ca6b0f292efe1e783ae977b24643634bbb8cd6203c3f74b319c2a2cc470b482390460f625dcc86905d117a642d85e88f432b1449b85b70f412ede564845d029627325dac28310d2241a5d9c2d313e52ec63408a0b13152ebe4a78111022e19425d6c0fb052501ae114806b04592eae69c8d4e975314d4046823086f72afc625837a974f24cc51f4ba585b621a43f740098fe60022304c25b0c112e8e55f80bf09212e8622480eb08a12e7e33e898a8d1f1c9c3478720973b287451686c68bfb17f42bc4b9b872e0bb41918a4e9733064c006832b00762e3a5cbc03b06812e56084810b070210d25c9c621172324cc3c1466794fa199a5c7c27f0c7200d23d7c46b15a9153e6a287af1a8d0c36186854e964f0d145938342971b239c271460f892e183a5c5c3cb15a92e061e8890a96ff2c6c76b4b7d93a6231c5648b7b82a227324e3c46d138e2b225bcc6270c4a0a0a5b9c2cd13112dbe5408a569137217c44d4b5b87a224223e2cac90fa62d6c3e24b6994c225345aa408f811e2afa5b3c9d300060a4a196c90b065a18525afc75b14ce295a5aac98d16aa264a307c3250c1d2d7602080dc96af04d41144b5381520b6236fc31d125e219436f4af784aa2bdc1284b5180822cd61e78b34969b241c41f8b4c969f289c52f4b4d90d215a252fc85914bd2d2e0208342969303640208abe863f28cc18f4663925e198a5a2c041052529fe141884314fd215642a87ee9687253453e8a56968337fc5628e1f1c421ce46f5880a967f186c4804b3d959626ac3c54b3781b601a406e4b3585f2125c1a04b338452029c1154b2f85e60d22567c10902162b520a2c12d028a1e7a549c7e511f92886431889a942f0ad41588642917f) (ReplayFast.packedGroup 6 0xdea185c9af0b2e0e8c4d68c3e860338ac61a8c8b1ade0f6418583010e8a1bc473f42d1986a322c16846e3991630d455d43e3991630d47158d6f0de5061e7158c8b186a35bc1f18745153a061c18583010dea1b8a408ce2b1021221e71588868b3338ac2cc438f9c5630d46458d6f071d0f7e61a8c8b07bd17b661a8c8b0bd90ece7158c8b186a35bc1d94b2d986a2cb2374cc3519161ba2366cc3519161b321c2cc3507090b5661a82d48ba3322c2e843ad99160eb2005cc8b0016345c69642c9935e0b222c8c9af0b2132ae7158e329953322c68a4ca79916344a58fce2b1c691fde56587f7163e14223cccac90d2227142c447978f2e1e6260bca8b182d0d6e49d8a50860b322c7158c35060a2044646835a953726bc4278a9a994b2a8c16089d291ef052c12d860b11ee09420dbc1af036e262a4c6c2cd131a2e145b94beb99422faa651ca0b0d8a27d2650ca61011a2b1a64fcaa3089506562db86110329133e26784c113e532762db8a2f0e39326e3ea87f58fea0dfa64cc0f3075d325e58d89f497ff2b2c5318bfe992b0a4c1f382e7068d324e09a8c4c9923282c4fd4bad8206233605582928e9f1f8c3a788cc807f01cc01f8bac991f0f9c47a485b9032216a646cdff166238024d7c9af15923d245468f4a935f3d242a18f4a8e7734fc39d427d82aa150c4d789cc84f309f413c8292991734241008d0a960734c469e8b02991318243a44c639dd239bc6314c8796fe3bb2432c85f10ca0a0a5cbc3cf172d32164e1899298fb0f3c63e4c838d7a27ea640c8070df5183e14980410c1d31fe17c834898fb01041a54c7b93862d52135cd4504d6351a63ccd1b0b9e348c5d541eb959220a43e281eb0b9531de6388c6f0cb2195c56b49599272256244bc863112d1fbe3f78282825304d40944c758c12095a61bc37b186b30d43118c36912f24dc44b4c73964a3832636c7570eb20a0a139c3e704e62ac242dcac7122e172235dc85b0d7531ae567811b0c811fc60c587f098d3023c04687aa9193110446488cf12891ff620587fc8dab1b5433645898b122ddc3dc43c38b560f0c21d82830bf605b20d2c1a50c251a8670a86a11c2d319e1bf8d4f1ac5319628284ff0531318e5ea8ed298c331843c749bd8d3626f21bfcd6f06fd1bee6b786fa871b35bc1c6486f9ade21ba171cd6f05c50c166b7830486b735bc1ad4c6196d61e3262fc3890f19317636787e50e3931661e888630ff1315e1e78ac6857f0afc24b848e98ab157c5684bb3945e2eca629c54314ad017e02a805f0499313e49989068987130c5654bbb92ae2eea4dacd530e761d0c4da4c4d8a6a08a25f5c38914c608a2551c9c715460a4a2d7c5af17d5312625084970d491d2e679874b19e9229670a88a51c2d30fe7658ed295572a8c5554b8382fa2f1c376419d91ca067446c49358fd624d23ebc51f0acd16d643285b50f691efe56487bf17061f5a21ccedf08723b82609c7eb0d361e4a5e7ca6116851eb60b181670f591cc621e87310cd925064dd894096e319f40df86a48f8f1f043e38ad696cf16bc395871c8dbf03241b44627828604f431386de96a71d6c5494aab938e2d9a548c06917b50296052845294972ac43844a478d8e0b12522c441182617dc2524a198bf618f2503c5691685275e46388290fa5204e5488ac88e632b240aa8a908c5f25742df451d812e2f3a236cac507ce15f2064c25f04b22b52049c001072e2b1c5238093145e13fc2828863063a03244ff8a0b1581032631188fe812724cc317890b07a200040668397158e13fc28284f708da257c53e8c3914322afc28e8ac5187e13bc05980b70192024c2b48a6114ad024e61580930d7a2b02049ca2715c2257c0498a2714fa26ec15a82af0e620f9c16189df02c616ac4094731944e257c3848b1b13f630c4560849706b22b340b1877481270a7c0498709163611f44fd409386e20f9c3048255012608b2317c001019a0e5c56384ff0a0a13dc236895f14fa30e450c8933157e2b1427780b70192188c3108a750c36144425d82d318560ad451380090d2e0f0c39085b90b5618bc4ef84a50586275c398873307ce16043638a0713f528662198c4314ad14762368859072e2b1c555862312be141427f88ff16e111b661f84f709de141427f8397158e02cc05b80c9019a00042368ac5157e147447f82d30c4617ec1878c2a8a3b2afc043825d045608c4166851d0c46186c53a861f0d860b6c3ae866d00ca312228ec93304ba2afc043822b107e310c55f808704ba08c4166822b15922c2416d82830cda05542248c45163511b623686bd158111b65238c3918a224cc55f8ac51592147461c8c5112662afc5648c4f029608cc1f3870916363114229846d0ad2310c25d86231866242c11483d1059a107c5708a190d4911b65648c2d157e313c0a583e7163631141ac845304660554236866d148a313c0aa8bba948b0b341148c330976188456d8af90db22b0228eca4b148a29242b48c4313760da4116822b16a60f9c3848c33163612ec622844908a60bdc560841f03ce05544bb851c949730e46288ac916363114560844908a605540a5846d09ae292a5a9cac902962d4a525cac906d219b40aa84491899291e61c893312da291c52582db14ea17ec59f890b115a235a236c933157e0a0c53a85fb16122cfc48585e107a2)))) (q (q (ReplayFast.packedGroup 6 0x350233ac91912261884499859b0c7a22ac3ed87e90b1e252c5aa42578cea095a6cac677131519d60aa8c0710d6174c33a8d949b331f8c2c54d91855e364405a8b3b08222afc22ec18b1b150ade2af80bf056d0526564814908ba27326c7c25b1b1d365e06780ed15d936561e886e11666183a6c9c92b0dad36462af84c70c420c946c8895305f6282c530898b0cee364c5308621181e30e44348a069b2730b41868963181e30e44998cff180e15a459f85fb115a23626c8cb290316123a6c7c13904590ade0c582b717e1353e6a7838c9b1b06b44c54d6f964a35ba6c2cc371b09362e31c8bf09b13388c4434d8799021d0c6aa47398e7237aa6c2c73f19ed0d6e415835a9b0717fc46b4d01958a38041bc8d008fdb24c454487ed0f210e0e1c1836e9b0321644fb4b7591ae2dd446a4d7f8c4224426bec623017e24d26bdcac5106624ec5724d798b6e18426bbce6f07b919ce59e8e0c866b192c14b42118352161a05dc21101750cc619a83310e6d19b602d8140872719cc336435786ae0e4a6b0cac90d363582399c7330e4135d60e289888c2f31c46138c6e86170c2c3fa8df28bef178c2fb86169ae72ce4284484192aa21026b8c2d50df935be7068d6d9c4630926b5ce511029335666a8e4486173834711888711160c2a6b4c525011a08aa6b3cc71023631ba408c537102135960478c1e8d070a94341430b9c1230946778e5d0615358e765882c9ac32b2454588330f7d357e55682289abb012c0374cfd9a36348c3e88cfc9ab3397c7394d57951224326aacd1b0bda32042e74cbd842232f267fc9330c42242a139c8e511b109c613982711561025e011809704a532f615e843e98c7318c77e4ca99dea2aac77b4ca7950229c25d2c5ab0e392e6e0d88acb03661aac4d5878e8ffb084c00987fc92c7055c0ad8ba48ce3258c3ab867097330fdc0fd8b9a90df00440078b98875321bc1d442e385c60ea243ac86f10e92c7e171887487070b241c1435785920d5a443cb1f110d30c658f8e4a984b2c7c72440c1818232a21c6cd6907192eee67f8ca68a17142c56547f78fee2b2a541cc07150525f6621897c817b02f45604bad997a2b2a1adc35b15891eb60b487ac8b6b16d456249598c422d4a00ac011002916a615785a88ea31d445dd49518fe625622c4c589159119be35b866e900f2c6c61846998ec2254434c88ee827f0b3409f4337861a0cda03ac075175905be0b78c248a1714941f4850a8df7201c37d4d5197aa20847374d4d8b5619026a5c2051a9302041144d43810202ea684cc7118de34244c24d41959216240d686a49a7739cc7288e5c86070c0c3d44099810a02623e9cac90b121f4c54686aa8d9b1b3437d4cc79e6e331a69bc60904a934d6126806704a91f9e54287e69a67353c3fa4d2f9ca23962696c569179d34ae50488191315348648b893312151fde29083e90fed244649989109a3f1a5c32d4d1d8ba21f4265cc1651971201e1ef85cf100d346648b8859121d345e4998a751215344656286531a21345656288631a2120be434882e9a2717ec2c34d11958a20cc1ad4cab9c4232aa312c625180d33566f98d009407280c66a4a51958a24dc5284ceb98e231bc67589849a1f0f9c3844d0d90d621a45274d0b9296262a5a0cb410df534260028c269a0f0b344c54d0590c633d2681c5971dd92d064238806914b37ac5628e0106f21722378ce151c2e22943784b3199562cc45a04d019c1233ba67ec5cf1a9d242648b88591211045608a8bae861739cc7228bf91cb21b6c5eb830a99f7359c1c64cf99dea2a8c77b48f7988e23da67bccfd194d33d64fb8b8513e533ce1b88b2e99e3177c58c4cef9c3e32aa676c08707cd30f63118c3c99d70b0c61345f18be21762673c311118d0dee16f80c1195234a439d8d2506f6339637e85d099c7080c102827e99bf245c3fc4b198ea617e2587c0bf161d261e1b88320849f2c6412749838ba23492306c98713061832423c5d10fa91d9e42385918ece164266ecdf51c11336e3ea8c8099b32f546f98e6f1c12396466bce1f19ab32ac7224cd39cb22f5a668ca6114ad0dfe6b1837e99970a4c1f38320999317446928d38846318241184cc790922a6a662cb1b13f5130e5658c430985330e2988ad480b316e402c49b397c226ca374c6e90df51b5677a8ca51ded063e5bc8c2e817b1c9c33e86ea809f013c05e818e8ce319c434686d4998317d425247d787aa1f5a3c4c0bf0f11244648b8859122132fe1418ab98bf62ae25afc95f14fa2d7a65ec5391023146428745c9901620420eec623178507660ee81d90b9132ee3a88753050532e60af84410bea166a4cac81713291bbe2b686ee996f034c068834084db35141368d468fcf1f9c3c843b387661d044114cb5812e0a4a659c591106e1d9a2e6c5b70b9932c609a879e995f15a457c494192762502656c425191718044694775862e0a5c2d58774990b20a42e54c3f92960fea61ac2b9180d280e7008ac51bd60de45014bbb8d961a545dd4841901e210260bc70315352aee0aa82cd0f3d2a763048250935f07cc56849ad94162b32486c93d0f2122863cf823304591cf640b8c848e6b1cd439e8296909b26ac29f878c84f3351413c8d468e8b252c3cc46f582ea060438e46f3982e2b22378c8a1052d0f664268590874724cc486437b986a) (q (ReplayFast.packedGroup 6 0x2b245198d6099fb2b14497886310661ed2648c2cf1921237650589f48f3b312c37d46cd9a621b322ecc93b0bea23720cfc19f0bb1021600683e9010a1e72676c9331b05339e3bc8ac08cd309fc334815104a932b65658a7d0f1d2f062ce89fe83fb07f428849c39596157c494489b83e62af23facd1b1a62173c1c7471b92322f022e8cc3710a633a467b86fd0ba233f468d85ed0b9e1fd234fcb050f11189e186844884f709ec6b18efe800f0c9400345cb8a7e13721a9c651060e114a1a7cacb14c233b2027c08101c5001e31089c31266013c00383f119ce2b22003c621138624cc673835313861e440038abf0c422b2c499804f092e1c2460784c7069e1fec34f435393861e440038abf0c422b2c499804f092e1c2460784c71592172c1a987fb0d3d172e3c88497157e1c241b883770c121884565893312161c6c01d8c0f098e0abc2e5830d061228fc33488fb1959172e1b187fb1136189c44185cb0ad222ac3c5469f95962d344f6869e9a6f363c0314ced90861d92645cacb08fe34da63dc135045917a648b85e90ff13126452881497b30c3426a4b9f883e049c1164455860e11524e1c55f13852a6e09c8cec9387013c1fc84c70316125c247474f8c421d3a477c9330a9922e64a68ac8916b2b2c3b2878d040223ea3ebc81718f51a662b48764809f013c310893317b109de505894b04ed1a2e2cc888a809f013c55f45c38926154e1ba870880c3154c030427186e20ddc138404f8c4224cc48589190b8610342018ac919721a2c15685fb17e618cc45488ab009e282c5aa857f128a26fc3f48da08d171b1431089331216241c2e18403159232e4489868a8b87157c2e1468b94161a622e1cc370c4224cc4858ccd1b3a241c1bc8a0b0b861a2c69888b5027a056c55c8bf31a5a346c63c88e1115222ac2f98f37055e1f5a45ac6211266242c48385c319721b1450589130d311f5e7658e7b0e8239443c88deb189630dc42980c1001636746948857160621d41c68b25110216644458bdd0b9e34c430381ff126628844a58e0104ee2d5470686171916388c76f8c25113239747398bf916fe3bb47808a9b0e063bf47748ed317aa39bc72c8e451a0237cc3fa87d5056e1f5a34cc9331296301c33b86a5138626fc4e08b83118e367c54287c68d171a642ff859b115a301c3b185f88b87131c3c880070c4224cc48583d115c207fc6d68a0b0c4224cc48589070fc617fc34587631202231415b88ad116a22e44a289ed11b22e7c2e18b548d1724cc31089071592001c485879107a22b840c585ff0fc6131c4998621091e301c15b89ed128a1d8433b8c4911de1a2c6d5854c9b5b2b2426a83070c120abc12b454d928a1532645c387134226946454dab994a09f26d4c7c30d021bb213bc67d138a1a92138c27704e1369e18686149b4b29a4471885a80bb0174126465798e2195c6374da38e561baa6d0c9450b361f6c3634c858882321414b4d9b901e2ec26c8c3070525355e18684528aff231c4c8873d0afd19965588665069109165c1899080c718240318292847b08f4122822c9a6f29f434f4d0b816609fa08bc609022e0322583c0f3160d339e5658b4d0cfd2f4e12d8bd297db01341b340079266001c3108bd995962d344594bd384ba183a5d5ca0b12a6262a59dc11705251196235846515a92c1e067844a844f089c11446678cce2b2a51dcbed15952726064822a905319fc5644811926e21944834791926618843c1427b95923b8422f8a3a84ef09ec13b82928ceb18cc247457d8806204215ec2bd070d12d65e98ef4800f001c55f446d8bfe11044148a8b11b911760b9816d0dd503b606780ed05ed018e0438062886f17ec469439d90c62f62003c007055d04a62558282800f001c05a8b3b08221172058c9bf1382339a029c5b900ae18f2003c3250d8a014c49980070abe1f8c31082fb098e241c48589190bfe062c15b8bf1091e25140ee89e110d227a443583391652355c5e5857d0f7a0c343e085c50d8e11044e4837e800f07e449980530c423644483890b0f060f442af8675000e009401180cf144211b2003c007003600741bb80410c1e0d0c25080b1000607e417d8cb9118e0dfc5f9859b0c020e1c6cd40b1959230b429f815308e202c421b839c800f36440fc855f126618840308bad1216244c4838053098e182400381f902520bbc22e400784ae12d4564853d0a8232e46d0891912260bec2cd88d311560c3441982f71562001c4f489ed0f222d52465c30d10660bda3ebcc5b0dc51e463c8858e8ceb0eac1d38508896b143c25a8253075602cc02e839d85fa0e6c17fc2ff07390e1e29f815304990dfe45584410cfa262212bc53f160d014e36280528393348c5d5837e80a7015c02685b90c42131c0fc81c900ae18842dc8d910abe24cc6cc8cb903f20bec483890b04ae244c1e880530a7e15046d0867483932b24385853f02a603cc4998d991a6d018624d87d680a7014c17d84c7096a143c0598389070e12d40408061086e0724685848e870f232c50583869a170cf406d4387859a342a12bc1f91b22148c284812900a602cc13f805d01020ab42e3853d009a241c485878307a22ca417a87d7070e095a6d0c5fb1266366c4df89c1118e367e5058c0713d219dc0be87c70f231fa43c84d9d8e7e1de467b4d9b9416301c4f4886b0ba6) (ReplayFast.packedGroup 6 0x2b7c1148b3300da0f9c2158708878b044c04480d886072b1c29483c5075d01ae0358abe85d70bac18141778a862a0428740d19596257c38f406b80d62d7c351862312122e545628b29051a24cc483886b10d231b42918d73136610ac11440cb98de34240658b3280d7188c499890710d221ac311828d052a2d7c2c28ac1163601ac15c8283197e17ec2f0874c80d701ac3e18cbf157205dc2b985151592150c65c867080d70314061827f0c461a8c5ca8ac512122d7c5948cff123610ac2918ae1051a01ac11480d1192a35ca338c671190926ce04383e718651d362918b568b0b1a8c3118ac10d8a125c58d858516be188c4848ac1172a2b1467f891b0186031414a8291051a148c29f89b3012632dc31c45859592257c7058c0b0e9a21a42b4858512be1b144998cff14fa244c52b8a5b0dae1f1c3ed831a996f04d470b4c8f82a61c1a5afc623159624cc5a688b28e431f9439046a38c461a8c5658933169a22ca390c56d0e411a8e14a8291172a2b1414680c501860a242918b5f018a0a44146862312122b042918b95158a24cc67f8907123621ac4348cb7057232fc3518135191e32c265bc0c3018a0a34311827f01661c2457083711b8634da5afc509187a2d7c48d8cfe96bf2d7c65b81351b160bbc1818ae11a6d32de5608e17045209fc1778cb69c2f1e7c4ac86a3191f08b4114809b01a2323a6e1cc6d15252d7e5ca8ac50c4624cc55c8b5f18722b245da82e5057218e25cac8631b852b3e09a8b1488c72e542318469159d385618680a49c2718443208183052d09b631c829a84d709b41354b6185e60d1a372cb610dc9158648f85611249211622885430f1d1a8e09a801719c6148c035454f8b6e1a8a135c54f000609ac149479792962ec22b8c5fb0ae2211221dc5ab0e5610ea2fbc797088217dc14b4e119596150c287820a806b031401d80349c171b145c444ab8bfe2a2c2554e07978624247008deb18e538162ff89330fc6188432144c390d221ac2614e038d7a37f64af8a2713f537ee35e8a2713f536364a98d8c9bf328bc5b349b795821af44bb89b69b5f1e1c0018964848b2b043408a0b1bd2167412248278882209c6d74def9bde2b2a6fbc5431502141a6f8c08d1b2d37be4218d8d94c61d923eac2db159506ce0d98d8c86171f541854ded9dbe266c7704de98d02379e50581e69bcb2b2c29083f30b95378e15a87eb04a9378630085ff04a1377e564853f07e62eda557caaf0525165643185949bbb289c18b4ddb800e2b026ecc8fb11a5375e1668bea9bab257c51289f2849f093c1264b6b94fa1c7c5b5878e9ad72f546b58e708bb317642fa81a90c8905ae2ff816a9b4b02341148beb0a4a1e326b9c1f31b1d218644d8b13161d210643088408a1b2b2c6b9850c99a3254c6684d9d8d9e358a6a1c6bd1ac5320e2a185c6935714fc4d54b9f986e3392546c1f315511b8e3718ac08a87150c5468ac8963b307c17d834095432b1c0af816508821eaa0b3c16702ca185a50ac0c105be333248fcac7157e0f3c48f44af95822854257432f957e011c1974665864a1992450cb1d114126ae4d58aca86ff22a41bf4035802200d2102cac902962bdc05589cc810b08140424a55945e320a42dc7c31541107620e8b9e8b870c942e1457d8afa2b2a3f3ca310fcd164e42d8ac68a0f2b2c2c985068d93295456540bb873202ea1b1c86d06c50b9619182e4887b1b2421e4c059b4a2b1a0fbc1f71a851ff600787fc92cb259473249399b3a2b0238fcc051595072e0aa81cb0e3d161649c8a230b092ebe02380da9577254c50443dd87ba39bc73887411c7a20523dcc99115761ee256dcbaf158d2a764a68c0491731f9454e45418a8214fc45c8a56953b16ac4a2860103f2000c320818115b61bd421d8155146e2b2429f8ba11539228614088a0947b2a2c51e4dd386ee23d26e8c2c30f0d29a65348a6b15ad2bce51b89fa9333266446949ab93562bcc5c3878e8d331a645654aef958a0dac577836c9b9f0b342a5457f941615fa46dca7d11b5373616686790459305e77e8f35182d275e5648453161a113a4b2ce67078e2592343c16702c62b2451389d68c3b16c430e86869b9725dc37548bd958e0be445e4baf85da0ec208acbaf022a043c3284dc9820a20e26e3c1c10e4137160fc80c9045936ee6dd8ac893fb28944a589fc9b8718846e0c937120d2e265c489f69b7f282c5604ca392a6328a5fecbfd04fd02ee04180ba91e3284c4784dbd8d02298c4c84363861a220c1b14c7f892e31fa172c30905c936ee1838c2c9b7334bc73a4db783e6061409a814c9413282434e4da799ee1de45604ce599c22b04666877919c902960528448982b14940ff8c1491d7399c73287c90f9623aa6cbc1ff0a4a2cca479c8d71b4e2352475c8eb11e62b5a5bdcac90a7e2dea6b1c94b1ac5297e5628d9706e21c221c7ca2712be297a180c38f10460c046dac7411c790d4e564835305251efe5648a330f7d10f63b5843c9b6720b441b4db1957e010408380dc9b5f24bc2e24aa1954208a2255c933095536b65628c471b570a4c1f3830715d93686531884314ad367e5318b428b97172c5654b89971227d26cac86b180e19ac6ca4d83957e02241e4811101b1358e51389fa9a7f301c3fc4b65881a27f45b288dc806b062401a49b59a462c0c69f89b49ac3))) (q (q (ReplayFast.packedGroup 6 0xa34144853f00ce31b45a68f370e8a143c3058ac71c760e2422080a705820a5c40b81df03a6255c58d899283a7263465f8aa8814f129446c83e7014e0c342c08f0880cf067c29f821f157e02fc49980190fca188c4a287870d2616e467f858703de1e445108ac506f2241c4368e011bd6394462d8e7b018603140668027052a0a44146828915f2088c17481d30a7e2b14367893312a619c4132826f143a28046228ac10e420554305824d04aa019c1f382f7061a0c2446c88d304fe06a452081d9052d0ba679b87450a1e2b1c71d83890882129417484bf1e12029c3e18ac085d32afc05f89330fca188c4a2821f158e110446c830d094a1a4c2dc890710da288456280cd004e0a3422982f7014a0ddc1f38ca505820a5c58d88170d621eac5b98777155108865658953195e2d3434c81d3044622cc3c78a5917d619c448f8a7b059a28044918ac10a8e15b419786ea814f30dc42980c1001633846748da71a52215c5818875110a2afc6988d1b18f2173c305838d1a122c94168830a80332afc05f8933018603140cf821f019a0a54148828d0512188c0a980a7033e054c55f80bf0186087c0668027052a0a341448623003218041c382e9049900666178ac5099a376c67f8913123224cc00c89330f6e2d344a28acb088212945ec88d8803322cc4d58257070e019c04e8019073e08843678af90b0e074c414422199fe244c48c8933185e2b143a284470a1e0e6c1c480b7163630b44a5859b0ae622a419a40a7958e1d144a98b93181e288467f8b4d17022b144d58221099a0954300806707ca1ebc13f82b9162a301c053808d0b760c1c6dd87fb168615c46cf8a5d02be15822ddcabf10020a4a1f2c153135609544a9822100ce18042668933195a21143b28ba101563284149858702322d22174c543147508860a98387049a150c3c741e996d62b2a0eccb15059a379c560419f833e02fc55f419f8c4e2b1c10f86230fc617fc49989450882166c311828d052a009c066821f0c4e2b1c2ff87e3126625142208d991c0a08842f385c502ee29dc5448389033e2b1c40b81e903be076432e8b85120e1ac44f589e50f7a18ec3ee86d91581067e14b85bb033e192c3d387ab1232203c3468889066e20ec1f2890705d221ac60387bd0cd61a5452785bf0f991a366178ac48cbb264c58d46278c4e02fc55f4627851a0a540668df7043e188c2f3417982f21e922f3c7e30bfe23ba25bc5ff126613621c9c933147908863b08763180e188c4998906843f0b0c066828d0512188c55f80bf12662434562821f19fe241c1e8886910d60e4c1108b4d159226ac25b8ac912660c24224815502a61f943678caf0446179c33e8ac08bcf1e6c2fd858703de074c3388a1d0e6512de31c82b902a22ed42248ba10bf62404186808f11a628fc32e825500ce20041494393900a188c1468291052a009c0668abf01862434562821f16362b2c499890710d633fc06287450a7e2b1c2878389096e22a4313828d052a009c0668abf018a030c4868ac5043e188c14880bf1266241c4368cff07a21e445658b1b0a7e143c1c484b705f62b841c9886b05860c2434689910cd627942fd89b312962afc16184d5089205543f286cf0e32161c1ac83e70226179a313c639057205445da85fb17e6189a402cac9129614a2400c0410b0e046406c46278c4e2362346c67d158112de29f816502c2070c4a589e513d612dc13f830909aa275c22489d302aa1f946e38988896f05940b08b7d16e62c521c9cacb02c227146528ac916f6275c5e88446843f1e44402890d158a1a3455f8623051a0a4414a80cd017e0e4c5658933018603141618447099612dc29f89070a1e33fc436886b0d9e200433589dd0bf6161c5d6851f0236179c10f89b3162a342a400c6cf10022c6a402cac9129614a22f3c3d101b2201405e439392a61a34367880114162b02110cc0f10d224cc5a68c3912a6242c5c9816514fa281c6968d9f044215845da8bb9072515862fd890111ae179c0f68560921b188c617482992a633442f085488e8b2b2c29f85068a5314a4564468d946e12fc3a28ac887271a341c947e9881a11dc64b473d958a0f9c2668bed155d1b861f3830705ed1b0602988ca8c870dc45b040cd851a188c55f80c501860334319840b15922c6c6ce43358e7a264c0e1858f0fb6251419a86428d472b1c046852515b50336499840d159633fc5a683d111661d941c48ca117d601fc13f80cd15b519c62a4895115b229c22f0ca1d140227ea2c2c60b04aa0934033860907ce2cba2b9ca850fd2288c48643ff9b1a2b2a1fac40b00aa0e1a013c02707ea2b2c1ff84010c722afa0a3c25b028d14f61b88377011514a6513879887eb009c3118933169a0fd41fb84010cfe2b221fac02707ea18e455f43f587fe0fd4414451590c637521a0ca2713e5009e311802710da24cc483423d892e2a52035cb1b092e27ea013c06b158e0a54148828d0c46145467f89330f222f0c4838ac510d221ac013823d158e0ae41418b3f011e324c5498ac0847b0a3414a806b158e145456585210a120e5c31c8abe804f1b0417c83d1159614842838c6d0a7a1b8411e8927004e0d0447a84a306e60f9c09c8dc4847b32c409a823c8a2b145456288630c46303a28acb93157e01ac563828d05f20f3c28a8ac10c462d4a28ac535011a) (ReplayFast.packedGroup 6 0x1dc43b7854a9103254c440889b12b22b02440c74f1bd62b04422855f16262ffc587487799f60b8a2c5c58b05c5211635e883b941e21644fa46a9945e1aa241bc6cf0521202e16a8852901334a4692873a848334c42e782408e9f333416f80c11012333416f80c100161d3c68d8d2710ae21d44da8c371271202669888090b9e21d46a98d3d1a5230dc49c474f95821d3c405482985ea1c22405cccd05be03046ad8b1f100a30dc49c48099a62002c2e7885c900b002c69488568e4b16ac39246b18d622b02366cc0713fd17b62f686cc900331c432c8c6e810b004c042431f8d2e0c7a2e0c6970b8106860fc8d8e82f305e40d047ef94662d9c18b82968d9b361c36647e3886a035c59947d385f22e5a055c0ab04591f366d985908f6b008c00d8609010e07cc3a447a993da130a3d3c0b10b1d1b9e02386e68c97192c56547a58bfe24cc469477d827218245d4417982f21ed23bbcd01166233ba0e2c1c1038a1a923b0c08d18991d2e565852307e607e42e547358a4a1cce2af84030a251c762af869e8dfb33bc6558c8d1015132e0468b3288cf0f6c26584668bdf17bc563403f807e2b9a379cac7079e22f2374cac70bde338a372cc5715b51b66564830918591b0649982688d631b9437546ab8cee2d5440682828d1b2afc04683cf15d5197e046865e8cf72a042b2878e8ce32d9c5ac85ae818f1f0c14e4099818e026232ec54314fa141a329c16302be058410d8997041a2aac4ea44c1946e130467a464b88061d12313ce01158a0de444245ef879e1a8a1adc65306b517ae39a87228bcf26c440142d78da221ac16b45db95fe29420edcac510c6076a2ddcce10ef211722c5c9b519f5161649b8b0a8b07006c011808a87bf185c1ef458198da23f22baca2713fd11ee4368b1b08f61a722b9cdd112c915c65628833146616d22b0cac9060e116c4eb454d90ee22046468e0c8a8f00540bd8ac912961bca226ca330899142e61b86fc898f29dc3c944af944e1b3c66241db958a294451781db0f4111766748cf6888f0ca43d4443d811a08ac6b48c5e87cb14d46c7411d8fc20472195c32b172d0f3611d823503a90e7e1f9867a871b28dc26086b90e390d3615282b315a90cd60f9829c865f28bc43189f6861734345ef42e990c6301c56282b90f5e09fa11ec325047905ae0ab87eb150624cc0b542d1904a20243f74291945e3412120cd3d1aa5051633588dc82471f7c3f98ad681472164504402795922b2c55f80c50186102c148821305d20a3c0a28abf017e2b2406280c31596188c205828f0abe0a1c2aa855b12662b2c10982b91786242c4838783158a21b460389330bf6161c1e88ac10d7a2afc0468ac9159614fc567815116f62c54505802704ba044c12a80d9008e0b42013c2cd02a214fc2fd83d112662afc1f3802702a2161c55f808d024e0c2c04e824101460d341978123095d0cbe5a5858486170934168804701b22c9c091811a804f09546b48de31632176c168845d0efa2df4023802716e50ba606280c31596102c13742d18fd60b342c38ac11b9e02f4375854d0e5a29dc544863a85232afc5648acb01860314205853f0a150a365cf8cda84df2b2c105874484d31fac2c54265945e2fd2117c2cd045e3732111cb4b0c11088648c89130ad9087e1e8890a84230f3460641ed944e26f204fca0b013d02c6134864b01610766505858283a72c6c6fe419f918a2b32066c2cd16e62e1c4c740cb918e02c46a640a7958a058c2d68e130f45009e17d83468033067c698821f019a009c7658295051a0a243118abf1896031405f8c3718b6214c49980c100322b244a5890710d221ac05389330c46241c435886900322b240658019159215d455f801915920a5414680bf1266188c483886910d631b46cf80cd0a0e150c10f8c070bf617bc26c82970fca2512065cac70aea32fa053cd1b0b9e349c69e8d530d9e1f9451380a70d9e28845628ac901961f945108ac51266241c4a581d3169a29f46d282cd087a301c2fd89450ae1074e3f2886d12662b2c28389271be214942a18ac1057214f45058c071b3a17ec21b84c70d81032e5638ddb1ac6282c56040a799c20f0c67487871b4e31e41c681d903a62d3461180cb05a2326c05341d39592252c4998507124e150c15c8687180e0a5c2fd81d283b32b244998ac7088232e44ef84a5118e2ddc3e941d38422166a053cedf1592181c73d8a211c022b143c88379186e214c060800b0b9e21746f58d1b1a4e34f46a98875110a2c947068e23110e37cc6808c31111a2f7444c8933120e21ac4348cff0ae6252c5a68d2d14fa2d0c71e8a5914ba39147288e5f1cb236e47378bf917aa2dfc5608ed31dda33347748f011dfa1c0c2d983570b2220dc4168823102a2294374874b0bd61a1c14b81ed1981019e17983ae803300643678abf017e24cc0cf821f019a009c14a828d0512188c5108907158a21ac03385f50bf62ed433582b90c72029c29f87af0d562b1c0e985c11581074e28783891636074c0db881711720a5a0e9c5bf1581029e483886b0cd621a45658b9b0d322d346eb879a80cf2afc05f89330c46241c43588690f2233fc3f286cf051a161c4a281ef0442087c55f80bf126600643f28623128a1e1c34985b90f2228845628379120e21ac434886d1c0237ac7288c5b1cf6067c0668027052a)) (q (ReplayFast.packedGroup 6 0x156c26687af079e2cc40a78449089e13c44a783bf07712eb65648b75173d13ae2758e0084272e7c2c081ff055e1024109829f031218e40fe4a9992aa2a62260c70309812ca653a878294571b542b98c62858f359c1638c7693ef3b2c4dc44c186de2ca225ec863158227dc5648b970d02282c2608cf50f2a1354515830d097a2362363cad70d8e29dc6764ba9808e03625cfcac10b02082c62a8ad515892e6e61c82da9367186c4d94b97881a23725c9c30d0f49084e0c28213053d2e0621587088f2b24643e58794897b12f456046ff95921bfc5b544bd8d8e1f2425e86ec8aef23842bb48cd9592054c29f870b174223325bfc3c1130d2b5635e829087830ef41e08ad486072b1c17c83cf06052dde40a83b6966300d456383e916612dd60c28035158e1ebc1f48b2f03112ce6164838296530b241ab4b13958e0f3c59449f59cb22d8466b49db85aa33322d2c93b13b61692457ced3115d26864158a3e876f39bc1db43e387c632ca416c82d1dfd165e2cb8eee913b2dfc44e48af96fe3bba447ce5f1ce9217672e888e90af397473a43ad875a21723e8c7d110ad21d61d68856909f3cd445745919e6a213a1eccf3507b115e679b88ae86df3cdc42742c99e6e0f620c3c08f0af1002e0c388f305be33a42858bbb1a461cec67d8c731ada39747398bf916fe3bb469c8c671be638246778e451cb239bc5ea8ed31dd23c0c38185910016215c43a89010b32222c5ee889f0b660dbc1648f60917b150c4d0477d803a1df2453c755167105ae4538ac6828704f40a1816a847b0fc411e43d38aae0f4a440c9f515911b8e45e86e2863f0c7c56443f787ee22022cfc1630b3d00d600680348eb72c4c3ad48bd8e7e22f2155cac902a6273422c84cd12860dcc1bb82ab12a12dce6208660846307e42918230967b2b242668b3c944b289c36789fa8db3166444644099592102436c49d1902e27444c449dd944a2b121a5cac7079e0be41a5830387ce2ac404483028dd324cc50c45818dd2160237fc153197916063678ac11416277438286ff13f633d44aa895710d618942c04b6b9592102c36c827e8dd31ba40c5855f055e00645f8452f8c4224cc4f88906892b2d842b9432b85f20caa1e9c4950a5e0f4c2b3410f8d4e043c65449cf896a2b3c18889ce96cf3bd477b89e308de3422301c9550c051d6e6ff8ac50ce61d6a51ac41b14690e2e1c583488eef37d4704877696c7009401186a096c3057c0b086f096bf006c00e86a08eb735b439c89388dd32b2c3ad83fe84072b1c10183e90dd1273e77a8ef7096a2b0c4e7864c878b0f1455f4b598f5e2a225a9cc5b0df51c5e3c38bd68227044c702470d8e1a1c5c4fd4b4b861a23625a4c40d12a6141a5a0c6fd1c89286e6988a1a8aff252c2bf42a3855e0064151474393561d0c6a749ab930626aa59fce3d1ad9248e6778922967b05241a94b3994c6329a598ca89165f2b1c1e7808316512c4e3398b14927337cc49c4a1b93062c4a502c9831a39263e691898e9273243449c49f7943628144fb452186f235ba1dccac705f214841dc4b29958e0be429083b0964f00646ad48fb8c1223ea04bc01b012d2c9669885cf16812c5e2918d36962b0de46b641c98b9e0722589cd3915ff173c6334af98a862eda575c43b1909229e04688a6944b289467e4adb90da24fc48348fd82322afa399cdf311f91c662dc8718842b085458247019bea1c020aec15b02ba34420bcc1791589113e564844b1672113a29bc5370a321cca461c8c315950a761508b1305392b6665a8c74959f3bd44e78ef68de31bc41bc8ac495731cfc2dd8cce955f1de46b88846931b33844c649399ada24e46468e089557182463a86011bb12a763108c0e951300d413f4a8599de34cc4fc482986e220a23bac7e50d721dd23e1c7c30531296e48d87f8809f013c55f4a518a56330a4d0c9a1193d1cfe39f8cf717762c5c2854179925e05e24cac297118e265251ec3e7008223d2511c5b901d9285668e8c670b9d28265ea8daf1cdd281e66682d493eb1014184881293d72b2425f89d684e717d4139471980ae1c62029c93300a527961f4873493bb36a456047698ed225da46ac44111a927164628b0284df2b2c2af826e8e6b14fc0fc8734937b142c42349b3925e241a35ac2610d6926ae69885cf131f34e46a742d585aa33dc5dd8b171ae126364058ce9177616ec6678d7092cb2b0466687791b09162e1d6858a90ef1f444628857160621da4a8cc8f159124e67128c249247389461848879c4a221a2a6cb3d0a99243659e8e0e92032c942a648fd964a383a479ca151a4d23be50a8d288017285400540c18182349a462c0c11a511f46060800a8dc71b8c3e848bd8dc6349239fcc370e7d214e61b885285ab0b5439f42d185a20a0a45ccaaf158919ee33d8aca8d571aac5b140a782c2029a3eccb7511e519e635c87d90f821ef218fc969063d08be33c822e91132a7456545838042160a440c1f5159d209e6e48abe83b3254c0ec459f82d2209a193ca7d1c2100d6193803484cf318456540b184ce02c221bc933086d10ce219859e90fb21f434e480595821d3c6f588891102316c16a884512b220143118b9090132b1451787a08b17215c2c548059ab6214c0608ccd127220141718cfb10123394157818b095922264b5896d0e9e37ac53a8b908ee3) (ReplayFast.packedGroup 6 0x29f464147ed8d9e2bf2004c93d00111e5650687948f1f29645398a56898328b43f6428d9a362b8c146409987320262245cf01091509ee7708ed51dd23c0c13d84c087231e3c14141e389720e440f14a8f95962964539878c9403280450e86cc8b43006c2d04a8785e62dfa542c4cd0ff51aa63ad89391c021aa46f54a83960a08f251ac42b069109a62d8826894572c743d5451d8a3a36b23aacacb15021d543c547698e521cb43b44a15878e2f5a4fbc9530145271618c89f68f1f1a542df478b95961e2c3c746c9959629f44a68a610d911e2e5c3878a937b2d7c5b086d493432e9422049998d96347a4cbcbd71b6a253a219cac707e614fc219465d946620cc3cc8691081a19743df474588161d124cac3191d9525464a58a24929f20846b5493b9a5e223a0e0c1c11ae9244600c87f091e30c34190479f826a07ec3cf48d79276268239ec01b003a1cf2458c153055e14fc69a41e388ae128c0f14323958a0c2419182f68dc32b14370829290cf2a0467648499b562b1241ecb2317dd20ee68d8ccd0e7e348c1c2883a8e4b1a6c3f587249077346c50a8ce6892b2d7c24a47779aaa172237fcd310b9e15cc6994683892e0c9417a8371069119c62fa85868b4b0c7c2d2458d8b1a2b2a2f6c5ed114915ce67085728b430ac40f98021004614745868ad88b2f2c9445245819a9e173a2b9cac1199a1de44de45678eee39122a8ca851c89146e0f9868289fb28bc35e867089c3282c60d44d592a60ee2268c19107ed130e1cb8399160912f616d867a891728ac26040399e0200e2236ced50b2d0fd656087870ae623c460c43ef945e254c43183cd941615421dcca0b0d7a27ea0cac19515890d2e44e889f0c0e3b8218cc45f09f9081e4298ab882af23bc581406f94162f0201cc89d182d00ce01c8acb14c600cc206876500722b2c037875f0eba301a037cac1141600cc2068581151e0abc01c8acb14c61d94100875f00de0a7c0ab848717bd01be20682010ebe0a7c2438866806700e40f48ac900de00e45658a6315821a045d582fb12a6282c4c883190b02099c4618b6d0a8608043af875d055e054c14f8d35180e13442288aa30d7a1a742a88033091611e438287090dd6168453f41d586ee31f2056c95311b901be01c8acb12a60ee42c0803500722b2c0f48ac902a60abc26683191582099c2a18a810ff62edc4e68309040e0a7c69a8255049a25441f386010082013435e81d5015a0f340208325092e15742ab893300de0d2a1e6c83b079a0f3c1ae83bf11e90f3656384c311b90efe23d833e87730c642c08ac503ba0abc256428f8bf60a3a004ca7b00110d7617d82f90d02298c5d54319831a062c560803915960c3e4a983ff181223720f4cacb12be07a2181ca7512210ba653a8c0e85570f641c142a78a36159a150c43117010a3e30d830e850f24cc61042198d02282c4ca4213926611b20f0ca0b1a85053606e8bdb1689052605f84e0822b0c4414b4095999a1cfa041cf09109100e601c85811582082c62a894b141637ea022c997133100e601c8213164224cc5cf8ac915821a04505808314de2a640218035008a0a1c14780c30816025412b8b6b04320532022c581008a0abc256409599e2293a022c5810426157c49980831a3237ac3a78b9f06f200d4666873f008600e4537874105be2b0450586811d9639ec7848b21159213347708e511ab606340c28b11008a020c499804300722b043408a0b14de2a646788a4e808b271437f838704ae054c5b58cfb0c02025402282ad120212f40a486c30cd638044368d950d4a324463981151b1238ec4458d6d17ba25ec5fc8c87113e078408c870d0e2a18fa0f0ccf9119a3c0427d8cc6822b0bec26683cf16b222c457082dd11ae236454b830d1179020e1098b21173e2b2408a82af0812095c041828f018a0fd431c82190299020e2c0821316420abc150858104262c8408a8ac9055e14fc0a98d3504ae2e7c2048ac70abe2b0450584cd031a06241568083029221ac33583cf19221c1418c8946829306345608933172e0514466861f12160f4401b4115958e229c0138581055e12b456383cf173e10240c482ad010634345608a0b151e25545608a0b151e255c18c8a828087187c41f4039842615542ad8b2112662e7c56484cd07e6052415781530a7e135438583870e0e18040378b9f02920abc1098b21159213341f9853f02a61c1c026838704ae24cc08a8b750c460f344858783120e010c01c83d1054d04565cf8581055e084c5908ac916ea0a82037c04d159204541868d1911b2239c155804100de07844a783cb07de0d7447a42a790da23d20a7c7fd16d505260a48cf112662e7c204814f0c4618e461a8906829f160415784ad04262e7c01a8ac907e615542ad84cd030a0a3c3858b6b022a02043614149975a052406180c50c462b1c2ff8ac907e6084c5908933173e1334483886910d60ba45988cbb030e053c3cf8b1309e228d20a4cbad158e2b241f98581042615542ad8b2112662e7c26682a70772150c0a4830307722e7c2a182130aaa156c42c8a87158e2b241f984cd1662053c2288115107a20e40208b3c86070f3c17c8b310606053c3cf844908a2250c20f830d08b204544a787090b8a0d741df8afa96632b1c3d78b30877316045cf8213175a0a9c67687a5061a2b1c56483f30aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8410c8ecb1cf638ec56387410c0a37ac3a780331596157c1128ac9199a0b7c2dd817719c2282c53786bd16da2c0c3bc850b1a6233243a189011ab6286c49c86d917ba082c2388a2f1ca225ec5fc8c87113e24bc1c38c5b0a7e143c3408325152a064c0c883550b6e312c69887791ab6338437d8c71043a0f7c1358d090aee18a447b4355885e39645eb89b906de0d5c1648b1d091a1c241bb83550daa204c0aa85ae84cb38044fc8cd71ab22fe4643889f1ca239645eb89b904f60dbc4118357102a0b2445283ed163906ee2db8a2f1592282c35e82b50b5237e413281bb1282055413e881313a20c3427ec27312ed123654c82fb0166262c13f8957055a20421efc7270376072c6f143878abe082c55e431984322b1c5378ecb006605dc6988779044a0de43a08e3b0c0a37ac3a78acb0abe356c73d8ce10f2e09dc30388171ca20c64505894b0d7a165218cce01110a1a2c5ee8ccd05be142c62585bb143633245b68b0313f21d0c66b85a31cb22fe45eb889d115e2bec1ab82c9163a20c44118815114a09ae6ad861716a50866565855f04d60864565855f0b1909ae2c68ac8843318146f580330ef205dc6ad8acb158e08942af8ccd05be16ec670850b143638ec4778b031a6233243a18939064a289c728849710520de43a0874f1cf63b7c10c8acb0066289c56387950abe20cc49786bd127a198c4d488e311be23843f78b930b6e225c1c3894084333804442868b13f2335c6ac8e5917f21b6c5eb8d03113e0c64537894b15f61e641ab8c4b05922c7455c8823102a229410c894b19c224f4430868718b60f7a10ccc811a8a351c13587b102c608621ebcb870df505de56381770d0229bc5058a9910c2050c6788a4e82ef2b1c3ca803309821af4565855f03fe148c0bb8681141612dc676876907161bb43e48b9c87171fac34789a0844b2b04562892f0c0a2b2c2af8033044a082c35e8863145e345456484710a7e143c5058861043a16dc4048195056a378c25d829f0c1605440e586230c7211f42468727156a02cc1c54195958a28bc43181950c3e186c3358594844b2b145638acb0abe00cc6be859f0d7a130451784fd03fe1a045378a0b053211f424684bb056a1a3c112829708821cb42f186eb008e2832112cac714de1a042cf892f12de17dc14b844114ee05dc2f1822508860f5c48989190c7628ac377460590b22b043028ac71776223c564448b8daa122a302c9170ff1168e71d893913f238ec563897b10ae27d430245279582168c3958527165119be6b88b608b7f188c5c84563910e335c2b1456b976e0d4a2b1c93b16810fb65b386fa85972e4430d8ac10d7624cc1658a630d02284c42186ab14fe079c4c5875d0d6e19bc6d0878f165229ec14b81ab158a21442b185b7122a21e41f6849914a506ae2fa8a7b0eba1adc2df86811592100c398827d061a272c46c856b0f921ca43ef81aa96532e7c56049c392662ca2447c94b169d1c5e7658bdd1276223c72c893102ca057c38b44c39596157c4e181ff09852eee565840304dd11864c284611acd2ee6565820b0c952ebe49b8d788a1b2b2c29281ff0a192eb615a8944973f168c6d14b938d7a289c18b4b5390c22d4a123c249048e2e4c40944c389860a625cbc98d19c22b0466687791ae233225c3c86118b52dfe3118dc0921f1d046ac43a38c460e8a43fcacb14c62e4430f861b1bde1d7453f487390fe21cc487481194ea204214dcb05053529e655c889f0b222dfc1c145bd94f216f25c0c99513712dfe1ec87031dfa26544164b75979617c41414b6d812a23ba5b5ca0711dd2d865028afe84f32d8c5af827883db2a2c6ee8be703d915462a88e58930739441ee474592f624ec3a0874487bb28e449d8e5907b924c65fc89828fcf24c43f34b5992f62d024c1c6db161915c6562892f0ae11ce66ff8ac51306222c39c89f8968f27e44464a1591322fe450a4b4197ba2fe43594a15990e15e456c82c90705228e513894b07712236491885d10962f7471e88990e822852155cecb0c0e227445782aa885f1c045a0441b883610bc28446cb8e822232359cc87113a0aaa2b3cdff0acd0aae4278ad905550e1e4518122862f1acc5a3831686b7082c157838685a71b2c1ad82d2967326e457ecefd0ecf227c04187669097248c66b888712762bf23a2ce3d19ad15ee0fc853f0af60e643a247678ece212c1c14b3182862f920c6c18d11ba2b02590c66b07212c7677e8702910f39444434b13940a16021c8cbcb072127164868d6d12f62fe436d8cdd19ae39645eb8d03113e15e44e2835695fb2f745fc8afc9623321c56c4b0d9a06227c2bc8383138b0b2456c89c5010528564bd857917f228541c14afd990e227457d8ad9167128566438ad90591223e72c888f17f2321c1a5857906ae0b2456c8083195228544dc421382c605a410945919e0616421b7cf0306dd16ce78185b281073c0c04147039e061c0a57dcf0106dd2b66780808295733b5477448319da620c2486cdf512191d9e78487668af33c242bc484f9e12213a425cf09109521766c4885c910f221c42e45998b322172445cd891115260e443888a911b221c446473b93061cea37ec6fd1c8d28e66778e4694572ebc55f465d8cba2b2225ec4bd15951a0e3418bd2941b28e451547458e8a2b2a3bec0250ef9183e341860e927b) (q (ReplayFast.packedGroup 6 0x1af42018b6f0a7e02ec5db82b1018e10fc10c815509ae34fc60383d103ca006c307405d959202240ea817d0abe01c419281e915060ab411e81910c722cc41688ac901120754560855f080614fc5db820b00e205f4628807b14ce0ab403983d1079634fc3ae84b314ae055413e842308b2115c1cf834d00b901ce044855f0416206c24b8325105201ec038860f003625e403e84ef01be12ec3418073022208c415984310852138c33241e981260bbc00a417d81122b240ea81e900e2254c5608a0b1b7a2b1c3d7835d079e0c94201820b0a7e0b2c570817d03260644582863907d20c2a0becac90112100c0ea803315821af4563868103d2282c0388a6312a637a46de853f064a0d741e782cb15c205f410587af0abe0a7c15a87c30c4618e46078b7b13d209ac652430b92f20f4a0becb8302fa0b04652838683d32b1c3d7855f15060e6459741d580e22b141f78ac0811301c456086bd061e02240388ac1158e1ea43ca84c91266002416887f91616099c4898a730ada2b0435e8a0b0d022804086c4990dd902266ad807103aa1d540198ce1199a0b7c560877908ba055c67d831506f220141f78e01110a1af4187832512a6282c6de8a631bd21a041ae83ff0eba1d7c6038d311d960f3c0f48ee11cf630e4499887f051e30746f58ae11c7a312c63980890a1635b450d89f919ae221c49d8bdd17f2321c01c89b9129e22941a8810d06150d466258ccd18b60d4437d43ed90b224cc58588590ff22e6c43e41d580e22b0435e81d5061d0f7e6b6856287af248c443874516810cae3ce88a485d328bc4318585173627ca0eac1d50629079656483f1097e1af449982d1181e0ba442686310c6a18dc2b58707058205543918977104a07944b142d192d625b44f682e883ab0c9417c849703aa07a456483f1097e2b0403883ff12a6282c531875d0ebe2134603856b058230e449982d1065626da18ac071158a218c61c85db1056310c18a428f851e2b4a1e9caa3070f2b244e689eb029636421abc0bf1b610d564e78671158502265608cf90daa02243958a2b0dd50d460b3876f17050cae023887316690c665608a110e5a1baa18ac31d09be230c4ae8a74861733346ad8ce107ad0b7624b832505de0a9c1a8870885af2ebc482899c854f024c177844680e32b04038862115261d5c3ac8c071266241a10ecacb017618cc105855f0e3a005c493405180a221ba0a1cac1199a2aba048c957013d01ee1ea84a70aaa0a9a038cd5b012200cc6708ccd15821de403d8ad50d7a282c10e8143004e01c4019807b15821af416b8deb15aa38045628a0b0ef233340488143043a009c6ad8e7b19c22b2c05d82df08ba23bc5818cfb18e60de443b888515921ebc77083cf1b62209c2858cf9062a286c7288ecb168d01c662d822505be11744778b0319f62b141bc88771c0222145658ac90f5e14fc10583cf06162cdc54b883900760b74038827f02a20942185ce0105ae37ac4fc8c7315962b2456287af06f23b8410583cf1cf60c2c0208cf91ca222347658de507320c52185c3cf011a036a16bc6030146255c4e142d38f06061e30d8bde82b72b1416988631365050e03d81e11581024656089330bfe1fac03d84c1043a07840138a0b0d021af43a882d702860c2c0ad87530c362c6468b86c11a26061c0f7809085af087403d81e1004e282c34086bd079e023439b8a2b0dce0b5c3b8877b0bf20c2a18acac90a7e0fcc3288ddf0ad62dec1f38a3709b609fc2728ae681230f3c0488a2b0dce1bac3e587730dee131c2b6426b8e562e9210ecd5b00660874135820719c22b0466687790a16286a135c21d1a6238ec563807b1ab639ec0198ce10e822b04666877903c20b7c285845d1dc233244778b0310ee1d0c2a6826b158a38041bc875b0db239444bd83151266346456343159bd627e466b8e5917ae24c2135cac100f62b52132c86313662eca125c86316fd08966988b9715fd087610e8ac082ef39ec442875b0b3225ec0bb421d80f61af45638cf11266343402181448377041c0dd41799cf615340bc42198d7a2b1c50789170a4e0c5421941798d162f7444c857907060b2456c8c8717f225ec49c875b09d637aa0bbcbdd142901ee565855f00f6103c208820b091223a203dcac102ee18146f5874f1596157c6ad8e7b006633843bc868100f634c41058bbb0a0e2b2476f8e510a8605e41bc821918b624cc5c9898d16d62c0c67d8901043a3b2c3038a0b12961a1c30b82251c0231cc1258623199a35c450d89f91246221c3a28bdd17f222646438afb06ae0b2458e89b9049238f466b894f114a312c37d424b898605da124cbc9121508964a58a0b10c6306a10ec3251596157c10585070a720f3c24b82f907a60cac63f85c30fee0dcc0c8834d053d0866105855f157905e60bb8acb0abe082c283854317762b245628a33106624bc105855f0cba1efc34b817911a617ec43241bb80820ddc6ae407b959605dc2af820b1776141c124824b1ac20a7c562819303220c941f4807b160a0bb42a34177958208941bc8ac70e8238ec3028deb0e9e2b2c2af8d5b1cf600cc670877902ee34c410c8ecb06322b247708ccd05be142c62585bb143633245b68b030e86240449c86d917ba0e1c62d82651596089410c83190abe082c564853f158e29bc3408033125e06ec14f847d0632) (ReplayFast.packedGroup 6 0x2b240ae8ac503462b142d68ac9106624dc5198ae5063e1e8c53a88650306344a0d1cac914fa20cc4a689370b6e1f1418f88c714ea1762037cac5172a01bc56283c103fe157c0ee851080df2b0423583c10abe07fc231853f080611c456281cb0782157c0ff84630a7e100c287838908b22b1403781dd080d01be5638ac50b6e24dc16b86110a9e068c30d87ab101e29d4517895700dd072e24681ff158a16dc2af82b50fca0a7c1678b05145e076c24280b712ee072c224448d972a2b1424682cf158a24dc5058194891b0a643118bc288d72b144318d7a88c72b2456285b713b911661e0855f17721164564418b83160a8c5684459958a218c6bd4265958a2e14420826487832b1456a8ac0815f15542ad8ac7157e0f3c02e8df1011a07fc6b48c150a4a218c1cb84f109f21a34361830b15820fa405782f313fa01dc1d78ac9174212e41e04457876a00dc0368af0888f20dc5624279927235b413c8d32888b0f9c573443f864e2b22219c1e11dc110a621d857e864f289c19383170876277a0e0c53f0806282c28c857d04be2a441b4895317561a9417d846b15c22e341c389a511b506fe2528d5711b106e60e081c313de279c2eb81bf03722622213cc690712328428744238c0217fc29f824e880f0ad43f284ba87ff231c4bb82970d221ad21fac6b9141615d20fbc1f70e390fc6502858087db14fc62343eb8bda20521e2c15f0e490c4e4a68a27180e0f3210bc1431a6501d62e78d311a36202c06082410625019e10b860900ea019a1dcc6230c420a720fdc199142d04565658ac714c22b041f78ac5022a12fc4448ac8822b064415c8acb158e07ec1e28a6112a61d945608017001e0fbc56283eb0d7a0a64311832514162adc2a180130772045423b83ed13d2303a1f6c9ff0d9a21a40cc8889073f0ae4564840702a20e7c40989331a2e22a45a543eb88f212041dc43c5878a2e5456243c5878a2b245638acb097e0ee424b819115822b245058acb057222cc3b68407059a30e456943c58d922b1a1dcc3250322254c5638a611582003c00983b90f1a150c54083c5064a2b1c53083b911110f165648c0109a22a542038151141611442ab855d059a0e7c28d86a50a2e0bec2358a4a8773064400780130abe19d21cfc2cd1416262a1aec05d157d0d4e6f583790e9e22121a8c9b116ae09fa197c2d519c21de4337432b97f2396436d8bd701050c5636d808286270b544c740839a06227c427808307050c46011801f1d9633e4359430f8ada3272185c68d006e26c4548829285d307cc55342cb83f6324a162cd1b101603044c689b519c22b0466687791ae22c4a15fcc4b1aa90a3e39f894900ba346a082c087020a037a055c0a90155026e04d89cc848b0d4c51b83b884630234299822a82fb321c0be42258f9a0e0a10cc379124508561bc888a828733840a1420b901a21520becafb137205f20f2c5ab0dea191a0eacafb02fb2c740be407980f20fa20d5ce0119b105fe3458b5882fb0b241c141579202221467d8e011ac2055a0adc37919ad045658282be821b128c2a9408387b22b645c080828177256c54f40898d721f94575407d97ae211c2a8407399fe244c2a440718abe2a0a02ec071006625645604033958201c4019899914c6289c4af86bd14161b343af8b42806701f41e78ac715821e5435e807114ce0f441ea8033017e01cc02e8ac90112254c50580ad0bc20ee43408c0b10d228b4621878f19a202ec2ef879b179a17942ad84fb08c609f205dcac1158e307c1f588df0ed2043203ec07d14162b0203ecac100660ac40448ac90a7e01c405d886b10d207fc03e805d12a60ee4560868100e2229c35e8c43017e0224584879b02aa1be4126894701d2269a063cac90a7e0fcc5db8a3d0ad502ee038805d12a61a7203ec07300e20174044803315922b1c56086bd065e0d7429f820b12a627dc45380ad15e621b4570851c80672b0403e807112a6282c6de805d0d7a302c05688691886298c0198a5704361e545648c53011207fc1dc8a2d0bc237a4340893316121e6c4be81550df21c3c38880bb0c8e18fc48285f5119e378414b83130a920b140bf89b68177193408a403380fa01c44a98a631bd2017401986bd015a21a44fb8bb1103a207c258807305f6282c6de8ecb18b63b845648d5b1cf60de471e89f71bd60fbc7008779131a33845b58ccd1ae21cec67d8c731ada1af4056886d158e0f3c4a98a0b181621a46218805110a0ee451685e114c6229c538822513f239444438bdd1bd638044c6815719f631cc6b68d31199a08944fc8cd70e8a39645fc8c8701760f1c475865307e902ee3bc8ce117ae26e43b38efd105a2d9c411832b102901f65608071001230e4499805d07da1af40448ac907e601ec039895314c6282c34088a711ba1784622886d10d207fc29f8bb718861e3c538807d0cb61e6c53a8d171612344c10f8ac70c760be43738ae1078a0d4a03ecac902aa09f422c84570842109c384837706e60d34383407380ba01c4562815b05d10176038805d011207540be8ac90a7e254c5608a0b1b7a299c6cd8de90d021e54201893318720024621828f14ae2c243c784b304fa06ac4e589d3048a26dc18887c9093205fc2228a4680bb01c44a9805d03aa2b24044855f00e20c940f48a83055a08f40c88639042a05f453380331582))) (q (q (ReplayFast.packedGroup 6 0x17e0ff855f096d002e2af805f035a07e40058ac70e6a14941cc8093157e2c1434f8c2b0cbe03c4474829f05720acc560855f039606b416b8403126637c404684bf064a01841e78a9518720fbc5da84930bf6344c31e811b0b72036402086e081e3157c00c80f117e108861c38293020632620ebcb67076506b602e8abe82db186450c828280bf2afc02f800b02da2b1c4f2873503260314632405f953a218c562400b8016017c4318ac482db004c037405f958207fc2af818b035a282c0eb8a610016254c4f489f10a7e08844bb82470bae09ac0aa81f312660ad40018a6102da1edc55f83b9053a378c3f5805f018a093c60786090c0221b413e88890abe01bc0e58191160a0b9c049878517f909f655f81f3053a0ee40628003159230042a984bf17862b120b6c1f3056a1fac3f2824f053a180402f816c848f25dc14b8b710bad088649988171b2a2d542fd81de83af057c0b284bf0016100c499807104e626ec18681d70a8629245398a7b089205544f489f10bae18bc1108d16847b21b4186888315d90896499867083f700540c041c18bba2a820d6c00b10b2157c268886d047a125c0c98abf033f148c02e82ef0f6a0684687413592321fe2005cc0f00160fbc560400b957e07fc2af82d70c460174562832519be1fe41e8800b0a4607a45488b050c1e04e46a5400b99be3b2c3a08ce7157e017468d8c4b10a603040ff83b91582157c0d185bb136a2a746668ce10a1628142c084eb1c0219cc6ad858b0a9a39445628379111637ac4fc892312f639ec5fc86db033e0b5c0c98191080621842e789e518b604d471d8ee1048e335c6438d31164a396444f88a517ae20544dc8823105a1c0c00585b316ce08920cfc74119ce2afc02e8d1b189607fc1dc8ac10abe068c54e8623199a338428584eb1c02356c7288ac506f20c9425f82d70326064403089331cf62a045208a7d14e629ec6988b2519be1fe477088610b9e27941598cdd114a37ac1e8891918b638ec51c8821102a2f5c4118ab902e63b2c0e0882d058e002a0b9c05d0f6a031a09dc05d0f6a194209ac94b144e0f3456040b19bb61dd2038c933149900563118173018a030c31982810c462b1c56080f10abe07fc192801511d204ec0d6813b002a030c5638ac1056a10ec0588071197226b2058c55f018a030c3198281144e257c09d81ff01e200544748623158201740588523026a2282058cac7056a10ec15c8a0b0626067c5248933016106b65648071035a27a460741ad8abe2b244a98a9509420ae41e686cd10d22b244a98a610a7e17ec1cf417397862b1209dc6bd158102c65648a61097207fc3dc89c1137e298436b8a57016207ea00acac10d7a024c192862302e604ec51b8a27145e2b244f480150612241c19c861482772b1c0b9849714c2124c2508093064a031406186330c462b0403082b50abe07fc135813b04d62b1c24b84a119722b3209dcac9097e005429b83091786254c17d833b067a0ce41b68b5503860d6430a813b0c7a31ac29f8545084e03620b9c325018a030c319828115820ad42af8a95091e2b2421d8ac1018a030c3198ac7187a0b7465c89ac81e32afc0b98ac7079e151c15a8a9d158e0f3c02e8c15059a37c4292808d13c21b3c56089330c420a2418586c31456001407880bd0d62309c496897682e705cc5108ac482e714bc15a89330c422d3418d8a9d13d20a14144855f0fe20ac40f2817307f208f4291843f158105ce0048a9d10d227844f48abf19fe244c48c83d1126618845a6852f05a235fc19281ff14c22f3c668878f0a822b242018ac10e421f1c0aa827d1396204c4c9837f13220c3417d867711b22b840b94181853a0a7c0c8863882e72b2449985fb1bc223441418609174228dc25f85b482db05b40c08861157d05b64998a610a9e188c310861b0c3e210c0f982e9117e0a7416b829b056a16ac1678ac1000205cc0b6863f17d229d40d68a0b0dd506065e78ac90aa2000c49987e50b5619242a48181071a2b022a4c1f314c22f3c564854917421824224830d15ee2a043d2455388922e841868609174e09522a8c62110c22afa2a7c003126629845e78ac90a922acc0f9854f0c122e8451b84bf158a218c3d0454f9266378c4a24549881a100c3b2454781261a8a24dc49b042114e63bf878111a5149e56388e10d7d146626f89b888ff2b2c23f871e8a2f15a456541f583ea31ea283c6230d1913be0838b5c89d7138c3108d5a89c72b043bc8ccd05be16ec670850b16c1137e5638e3b0e822dda1fac94b07e9135e0408c88893b006c010802300c50bbe216843105de26c46a4827e8557020c1558ee0834f0e24292849d034e164a264cac707d217ba263c1f318e912e651885bc877f190c1798371077d12de16b8b9081df03bc0b544b388ae05aa258c5f51972166c56385d5011a14941798bbe89332964565448d95961e3444487fb060e2b22235c2af0772241a231cacb0f161d9452e854888b30ab443243fb800e14421e4c2cf0d720a621c5cced096e1da41c543c19a3619cc4868e011ac22c9218fc3c91b062cec06c42d78c46188414c41db8522077447f406f957e0f040378ac103b62b1438e8001031f218c517818f12ae0fea0edc3c110c201be562806f07de2b020aec15d00dd072e15a87e5053d068e31186210a21060e4888ad082bb) (ReplayFast.packedGroup 6 0x2b1c48d87f880cf39443a08cd2807f00a4563891b19fd00a655f8029035a2afc1668c1480530f3c0148001002629845608bab157e254c69582fb14161a940d6808d0a4a07fc5f18d97007e21b44318ac515c2160c29e808b15460d1c01d8e03157e2b243d7830701720fa431c827f0d7a179c579823b089d00fe35e80ac805306b455f85250052023401f806700be0ed40ff8d97017e01b43304067879e2afa01fcabf079e2afc0d68525005207fc0468d97007e017c1da806d052601040d681ff0a4a2afc0468029076a01b46cb86e502d6017c149845701b218e447e82b9187224cc6898bb4807f06b431180d2805306b455f808d0a4a14145998001157e00a449983cf073201bc0d68525011a2f8c60a84f70a0a140404984ff12a600fc3118639120e0ae46038ac11a26228c5bd8067008223f406c403f957e06b460a808d0a4a23fc346830b1b7e0fa46b18af300ee2e82014c001157e141427f808d017e0f3c5b98023003e254c0ed87ed1b7e358c34e8af3159221b44244013835a2afc0098ac7011a031c6f882cb007e00a4034896b12da29d2069cac7011a12ca034c1ad0026031c0008abf158e37c404682cb007e2114560403f957e07fc563808d0de60f3c17c854709fe0fa456f863911d200ec017803f01c900a60098ac7035a2afc04680c7059637c40ff852310b22d6c069863901b600dc06f80690526017c632802907d1034e5638abf01260bc40b540c7818e00046518ac0818f06b455f8013158e0234291886d10b2218c56286f3079e0be40ff809307322b7c6f8806d088a0d42042c84900e3006c00f868480930bec2188d5e80270004077813b000206b455f808518a203bc3da8523034201ec0ff8ac10092000456080ef002621b4056401398a2031c15c801300e2246c52d88691a2d031e000808518a237ac55f874f1ab606b468d80c719c223cc560852301de1ed40d083e7199a0b7c2dd89b519f624043508e7b19ce034c154802b15ce0f3c62c8e3b1c0231cc6b68b1b1bfa2b24770845f09ce24fc10f84e30c36142c4fc82db19ae1b2c622890f05ee2fe418687411ca21b6c51f8e59164a2f5c4528d03102a208c55c8afc81a7021455f8c51035a03bc29180f10c7209fc156808117c6096412f8b9b033e000455f80ef00f62c6c25188071bfa05cc1e581168093012455f808102362f8a024c129079e0f2c5748a5b10da03c40248523001e10040fa879f06a208cc06984ac80932e3c474863904fe156c27984fb095201241528d3710522c6c2518c031bfa032420e824504562e345218d6482530004077807102ae21b41fb81291591055e26d807082770a44562412992be0d0208dcabf0186319425482350ffd01c60d68abf01de1ed429181a107ce03c40ff88f500e201044af8a271a6e01ac414411797160d342ad84ba81e3000404982e51592074a077c6bd1581031e56086bd035a00040428c51157e2b0403d8523126603bc61c88631366140c06388d705b62a044338565187503be562803501e2156c27d80ad1b6e21b40cf82ef01de128c2158ae107963712077c085035a314449980f109f636dc2798abf0f6a148c0d083e7006a03bc0ff8d37167a20a417a82eb12be201c13f86391a961ffc20f8601037e127c47388f081e306b455f87b50a4606841f3803501de0abc0ff8335053e068c0618185043e062426d8be111ea0bac5a240ef855e2afc27f80930a020cd46db8638818f000461c82af035a148c55f81a100f607fc5e1886318b2145412589b303462b2416d855b09e613ec0a984cf04ae250c5d081170299022613a8d92810b0004042895f095d02166bf8b95158a06b455f87b50d9e2a744368085153a21ac4348d7f15922e54562886d03d206b42918abf03421ed41f3896d05b60ab4038891b1a2d0216042891b19fd021656480c71b7e3112038cac907e62b9c47a827f008204ec5bd405f81de0ed2022c2cd011a28ac2488435000a372a00acb3308ad002e24b819e80032afc2af8001081e104431c850103ee13b40ff800b159229f4499801501e22c1456082ad10061704300861d025100560d681ff053612ec0408803046a08aa000c00b1592157c00087f1002a2b1c0228a7d19721b3c5608089144e0c5a022c55f080e07fc14c8ac1059e10ec0388a27062d00560058ac912660054008817a802b157c0ff81ad1ad20004022855f0026064400a4045808a00340c98014808b14940ff827f07d2021411f8512802b03c414d4001835a346c73d85cf03fe339c0058edf1592157c05f8623018a030c62d880b018200646ad8c55158233844c689b50b1633ec0008525011a30546f88d690b06394416686a114fa24cc0bd8b0503020d4402f82391d9637ac6668d3102ba181c4a68157065e35c40f583c1164a282c513870104321e643a288870c2e36bc5fc83a51896321c44e83050dfa39645eb89b91dfa2c742d983ef04920e0c7008e3d07c5000600c80bf03fe3154560862300162b242af8ac703f60054000829f059e24cc08d8247008a20fc14141fb817e07fc2af8c5503f505ee1e7808d0a4a005c04984c906522304176830d0776239c46d4045926629f465c832901262fcc21b85fb11c20c340bd8977054e0bec5b480451346175a123cac914fa32e434b896903d625dc51385d682372b2456285710b49)) (q (ReplayFast.packedGroup 6 0x148c0ec81c11b1e022a0d2cac70d36267c5458793148a110446a8903034a2f9a069c1f9162d022e27482928113022c04480d3180e2a72113cdeb114a1bf472c885717f2321c01c89971371022e11380c90115089e4598ac681172afc1e7838d158a01541928ac100ba0c4c046867f159212fc33c86c501160064113846314560b3418c40ad9582333416f85bb0ef233842858a050dfd015656086c5015a21ac43485170cf2017455f838d1416358c56480c9013e28b4579886d00aa2b1c18585e10d320c4c24c80c715ae022e0468ac50fca24ac00c81f301be00dc24e8b330cb2022c42483e7060e0d64320405595821b1406480ad17f601521c6c86306390e1e4c080d887072b14420818e84f3346c16f80c104821d047288e7b0b9e34c4285801308ba0a14423821b129231cc13c897a86ff39ec2e78d310e82394468d82df0182090467d8c731ada25ec10d806719ae27e4633873f12910dbe48d8cfe84332ae40ea8219132a20b43814045817e011200ac01507610d760088017099109de02e8df0806700cc55f421984ee08642c8400187ae0004446435187be0004425409784c6025a133c2671b4a2b2a0a6c14d157d0d162ce8b2086831ae41c8431f863e2afa177c05d05dd0cfe02e835086770004261433996f22dd2087c10f157d0cd612286dc80e30074038432989de2afa0c5c1f30315091e122824682c7058c1e2418383e6060a18dc4d5159504160828abe842b085439c43178a7e2fda189c52518462b2a185c3cf157d0b2e02e82ca860b000428642f181060004586426f8806000413742eb80ba30aa173c05d04550b9602e8be285bb017455242db800224a20adc15b0acd0b665b38abe85a301743da42c980ba2a32163c05d18290aa602e8d1b10a60302153c97b13f20a26036821a850b346c1f842818b16189a13ecb6119aa019a127cccd065d07ee44c8d6d03f625ec1c18bf91622093a13dc89903f62b6413bc24f070509d6033817c80bb017455f426380ba2afa127c3d900020b22039c00100e5092e5268aca82fb00040be4247907a2b2a122ca811595075600081d4847f0b44565423b80021c5a0bbc00102ed05e60008178846b000424540ad815a2b2a10ec0010439086e0008930843300041b7420d80022712102c001083507f6000827a83f700042bc41f7800215ea013c001004d07d64fb8aca83d72a1456541e995562b2a0edc3ef159500260048aca83b300042c641d791f62b2a0e9c0010c950706000874a819b033456541bf871e2b2a0d0c001004d067e6ec8aca831b2aec56541858002172a0bdcbab159505ce000857c82d73284565415d97d62b2a0abc0010b8d053e0008926827718bc5654129800220d2092c7131595046e2b28aca822f000428740fd94e62b2a078c95b1595036e53d8aca81a71db456540c992a62b2a063ca5d1595030e4ae8aca81770004284409380021372044c76b159501f6000847080e73b2c13b817d0de201b666b806680d3214c12080c106ba346a02ac86b10d21a6201fccd7085e27e4592844d1c0100a649985fb0d2618f415a84ac80270b7c22e89491cf639443a0850b00f900060d680010026254c0148ac714c201a40368d1b157e00fc1668863158a2b0433b8c07055a01cc0448ce111e609047708e7b19ce07fc55485cf00aa38041a983791a6237ac33e8e3b1d963944666874105be142c345845d135628144238bdd1a6627e42d18cd717f239646438bd713721d9c77e8ef7195225fc0e04089959200d40a740738002228c56040698002254c5608a0b0d3901560148ac710b2337a01fc00100522b1c01f895314c201b434e8b1a807f2b0401f800100522b1c009895314c2282c65186c503b202ec352886b041a15a416c821b04c6188402a87bd0e361f6c03940558c421f1c3e08088807f000455f81f9007e00a4563801312a62984695805500d20abc45882571582282c5d586a505f6024c0fc853f055e182c12b815311622afc06280c300de102c26683e7018e01043048aa308a9031e1a3847b067d024e28884ad0d7a13ec0c68c910d5e2bcc436899b158a2b84466406980aa14fc6ad8e7b035a07e401f80010052004c6708ce7158e254c5308d2b1c763b2c55f8ac1199a282c5d588a30d7a2b5434e82fb1dc22bcc562886d15c2147462d8c4b01910156564800111462b0201fc0010026254c0148ac714c201a40368863158a00fc6ad81ad03fe339c6958abf1cf60f541e58e3b1d96024c62d8ac1199a282c26a88a30d7a1a945798ded159214fc62580c7019233841ad81530a36034c14f8409031201540fe40d39592156c27d84650e15032656283791c0237ac68d880b0182090467d8c731ada173c69882d51292319c4fc8cd7121e2fe46438abf06a61b2c5ee8d71012e26e43b38efd03ae20b2063cac506f238046f58d1b101603041208cfb18e635b42e78d3105aa252463389f919ae243c5fc8c8706a61b2c5ee8ce7055e0acc1528ce10d4e35c459c8097958a0de47008deb0b9e319c4fc8cd71a362c9445287411aa1024e000801312a600a45638a6100d201b4431886d007e2afc0ff8d2b07aa2ba41e5889b161e156c27984fb0da62b041588097158a254c55f8a0b1756228c57982fb15920814424808507ce06ec07e834514da0494064406d95022c8c52b40698052) (ReplayFast.packedGroup 6 0x1bc0178ecb059610ac19f86bd00ee028c3018957138501de26d87d2805f2b1c1cc806f01c22b2466682df0066346c0608525157e023413b81ff19ce356c5608a0b079e0de40178ce10b761af456a81a1136a38041408cfb015e01dc6f580eb0a162d82057cd5b199a0b7c56380331a360304560802f0b7626d467d8ad5050238041cc806f06f2282c62d8933065e010c0758deb10b20b4a03bc4e5146e00dc5488331109100be563839900de0de401784f109f20e5c0708ac90aaa156c66682df0066346c0608abf03fe35a416382771ab613340c48a8902920ae403b8c5b0892273416a830d024e11844da858b19f602bc62d8c4b107502be07c802f03ba02ba07cc54d1c0203ac6f589c312aa082a075ce5101c23b845638e7b157e09dc71e8c731ada16644fc835119ae1d144f18e591412086a070c8a3158100be66682df158e00cc68d80c119ce356c560802f114603e2017c45d136a33ec01788a31dc100be5638ac101c22afc04681ff058e0b2c102842b07d20e5c47482cf005e1f4c051860312ae270a070c0331a36333416f80c110ea356c17180e115aa189a070cac719ce2b0466682df01d62b2418283991ca201bc56a8e0101f203845608a0b1bd6216449989070086061a070c45d18e6142c7658abf158e00cc0ff8d691a3639ec6738d5b1c7a2d8458a89f901c2166411d89bd19ad03e60ff8ce103421442075c8a31581038671e89f906a22d8c5af8608819f10344a58185159102ee09e83348163070400340938382001e0038ac080bf0e246ca402d8a160a12003c0b1127e3944003809310b22b1402f802d158e1d0471d8e0116c6008c04487790176001c0f040bb9dc202ec5648307011214fc7708779127e1d041a98e510d160dc46f58b63035a07e4291882905ea043425383f303b2116c58d8ccd121636ec2298137139a0c841e889131232338451b8155023e0d1c13c856f0dbe011c26086b10e5a1b1a05dcecb19f2282c0678089035a346c67088f310b20d4c3458ccd05be16ec4da80bb0a160a12067cac515920c1c1b88023004a30b42668153081a2bb4370870d03a2108c34940bb90b237ac6398d6d12f60e9413d8c871cf62fe205cc8ad0bf902c60038089016214fc56481e1158102c6003805f0046009405c8007158a02c45958ac915822c6c362894b15e502c651b8ac506e2017c002836b15de16e456080b101f22b14049837100be2bbc016800706d62b0451b8ac7011221a4435800503f202442dc86c501fe1f9462e871912ee055419c824c817322e4564894b095d02c63f28c5d126618444bb40139a66339c42340079582024c562885906e2017c0168e3b158e02e4009802d00be024c05c8ac5158e216471d8023004a24fc4858c4b07a2183c6668ecb19f2001a009c36d019e03ac3848ef5092e33347658c4b000f02242af8e7b158a380442c83530e822d8c6f58089035a001c3bc82071a36338447989b50a160a146398d6d0db22f74728897b17f222744f483710b9e004c56280051dc232e4058401382fa02ec009847d1a621c2452f8a230d8102ee73d8ac51c0221641a9874116c637ac04481ad000e1de41038d1b19c223cc4da850b050a31cc6b686d917ba39444bd8bf9113a27a44f880050b9e05f4033801300322fc43c48cd71a620ad462d89f90d1e185c2e840b9958a022425f8ac9158e001c4f480050eea05940af84b08127017c0498ac51582008c0128907127e0fd456484bf1171024e0498a370d9e33d2049c05f01261b3c67a4093958a024c1838a271591024e049893f120d024e562837106d9017e4368933120d00b656280890a4a02341e7802d0172017c075810301e604041dd83991582024c436832509b62d940f08120812702244848ac50c86185457682f70076241c2dc83e90572301c2fd869280bf00b40448ac5079e06b40fc890906e20bcc56080930b862584192803b19e611dc23c805f03a604a40a789871592150c15c830d07ea10dc603409381122b1401283cf005a02e4484837105e61b3c5608023012621b449989068127190c679803b163602ec07d8089079e149404682f3060e038456483bb07d2024c51240fb9996185409880fb081a2c6c51240fb9592102c15680fa82630d844358b1b05e60dc40d689d700be04345f98c070ba60cb433b8bc882432b2429f8151174103ee58d832d117622dc20b8d9481772c6c3f48b8915920c1c4eb40b9817200b40448ac5079e06b404685251c022d8c00280230b9e346c43688590c8633cc6f583530626011c01d8b1b067a04845608ccd1ca21b1416f88070182103402f83bb07d239ec15c8093180e10e467c842112963b2c6dd8ce10b761de428589b5140a0a14639800113f20b1c69982cd1b9e211c35887b31a6217c44bb40b99266241a049c40d12962dea02fc08d0a4a07e41de83a10176024c0998131139100b604483cf011a149402f839707320bcc1d780fb02060d84070802d127e2b6c4838783068e00ec13f82b90172301c2fd84a4805b02241e7808d0a4a0bcc1d780e1020603ec02f8399072e00b40448ac5079e023429282f3075e038408180fb00be0e641cb836510da21641a3831300762c6c13f86cf1ac602e21b2c933120d00b61b2836d10da00b413f80b91582289c61f431388ea120c67941c190c624bc483408b83f2)))) (q (q (ReplayFast.packedGroup 6 0x15462d8019188100b666682df1a36030456085bb136a1de4670802c80ab06b406a8005157e01743108c2f1c02333416f82d5118a1f4468d89b50752021c02a844706f200640ff8e5115c62b047658bc5078e0b04069825d05d638ec28f836f01be2a5c62580e1022210941c286e31a620acc0098433021e05da06acccd05be0b544628ae3178a346c4da8d4f18961b8a069cac100aa282c002853f04c614940fc825d16920da45e48cfe80ab188402a8007009e2b2205dc6730175026e3a08d3a811724e436c407b9ca2024a01ec829007a1c240868d3706e62942027c1e11581012e3a086d8800f03a41bc80050e8239440d68523157e0fcc07c886d10b2218c6f58e010e9e22140038d5b03fe013c03d82a100961d8471d8ac10d16282c0778d631dc20dfc666404f83fe156c29d81168097035455f80e9011601ec0258abf035a03bc07480f910b2218c43680050136011c574803b1b7e333439f804f011a020471d80d301ae00143a08e5101d20de407c88591bd6218c70080071ab60aa40d68d1b136a33ec6398d6d12f61d3c442809301de339c73d8b991ac63384770850b04fa086a06bc27f06122bb4403897512e225cc26086e70dd60c646348aad039a2ef2069c1ad157e03e442c886d01d220a4069409b83fe2afc07c885910da03a40d6852311ea026c3f180d7105210ac114409b81d22afc07c885910da23d41e783d1017e310402581ff035a03bc29183f30d86023c306865110c621a44368d1712ae2bcc424823d02720e4c3d2822d0a86026a06ac00703fe2afc6ad80f910c6380442c8deb10da03a41bc81ad0a460a843b082291c76039447a8dbf01aa31bc07140e5835a148c55f800703fe03e44368859054208a404787611c76356c4318e011bd603a41bc83d101ae183463780e3800a1d0472881ad1a36316c40580c11896276c4da8cfb18e635b44bd874f110a1a2c73d883b01de03aa03dc07b0a4609c416e8a9b05c9022e15d855b0a76119a027c1ff0a461d3411482ef1469012e0778abf017e03e4431886910b221b400280e900820ddc03881bb020e012c07288f5127e0f44485804f01c6022c04786131a2e18d431b869511c223942f540eb9ac627e477082888117133419180ea800f188407c885910da03a40028abf06de022c4318006811701046e94007835a2afc003808a81f7041c08c8e0481f32b04505869d12aa255c4998a75120d03ae5cc8a8880db38ec036400198e600143a08e511cf62afc4fc81791c7609dc350800081d32b1456a8ac081cf02fc083804101b9039604683cf01c90386620811317b502ee4fc8000815f39644cb4093911621743a08b3e80ef34c40e4403390d202ec123402f83e60b44554849d059a0b82013c08d04b62ccc3be8add05c1001649980051c7a009c56081db158a07d41bc8e011bd600bc0448d5b00ba333416f8d1b01820324505869d10d21af460580330236090467d8c731ada2b1c2e78d31157e0a3c63389f919ae24ec1a9888703c23b84564830b1cf62fe436d8083129e2294640857302a60abc03b80bf06522e8c07484c680ef2b0435e8a0b004e03244fd802f00ba346c34e8869181600cc08d8d311896173c0448d5b03ea076c71e8ac506f237ac7008ccd157e0a3c63389f919ae39ec16f80c1048233ec6398d6d12760d4c4438bf90db607847708083129e229464085730e2a1c3415780050402316c31e80930c02051c4c2400598962afc01380c91582282c34e886d03c22b240ed8ac503ea1af45798ac70616007c0128023000a0efc424804718b602f430b8e7b012500ce55f8ac1004e282c064803303b62b140fa8ac700ba02341858c4b00ee011c51580d9077e39ec073809318e22614675811903e632240578b3280ef2b0435e8a0b017a38f401381db158a07d41bc8e011bd600bc0448d5b199a0b7c02e8d1b01821cfc4da8cfb18e635b41a980c913f60784770869d18161de4375872b0e0a3384285807714362c944fc815b114a221c49d88210f0e260c36d8083076e394440a40af8712079a049ce3d004e2b040ed8ac503ea0de47008deb005e02246ad8ccd05be017468d80c10e7e26d467d8c731ada0d4c0648a0b0d3a21a40f08ee10d7a302c3bc883b070a27e44438cd712762fe436d8083129e19ec2cb403381920b343b281f302b900be56086bd158e009c18580c91416333416f8abf1c7a1abc5628e0103ea017431183531a3639ec04680c1005e356c0f98033157e009c563830b15820174046802f1ab6333416f8d1b01821af40648a0b0d5e2b140fa83790d3a39ec70083531bd621a4311817111463b8418d8e3d0236066c6988241180e173c67d867718e635b4515828f0dd6319c38289f90ae6221c66b8c81127622945fc894f062900ce3b2878b02ba09141668d310482173c67d8e511582333455f828f04c6346c35e80c914161abc70088a31dc20c6c6ad8c6714561aa405e86eb0b321cac38287870ae600ca03bc869066900ce640897b19ba056c195402f81922b04505869d0c461af44fd87bb0c4a04ec33b86f914561ac2013c027158e06b42928abf011a00bc0fc80330c422ccc01b809300c5009e563802f1582282c4a8802680670f3c55f402f805e0384563803303fe06845638525157e02341e78014805f2b1c2928abf011a0b1c56083970732) (q (ReplayFast.packedGroup 6 0x356c0028deb035a346c73d8ce1040e26d467d80d3009633342858b6113f2335c49d8067043501f671d80cf15aa013c00981ad001e38041a982a91ab6346c4b289b519f6034c03e4031800a013c0078013019e2b5470083531c76356c0d68d1b0552316c625803113b626d467d80d300960de47708deb1cf620ec4fc8cd71276019c10d407d9592001c7658e7b000a012c5ee8ee104f6321c04d8bf8806324cc002804315aa033c35e8a0b009e2b240038abf18e231bc5e281671002195c32a811900fa186c316862b028a19ac603886d120a17844fd8af30cee28b43528a69194a149c30b8ceb12ee0b0c34483070dc200c4391407d9c762b5403e408f957e188c05f807d800a24cc4858913123206b468d8c5b10160304625800f0026033c700835306f2339c0278ee11592356c6f58e7b199a25944da8cfb01a6012c03e8acf096a0b64091883b070a1b8c4fc8cd71276086c04b84c1050e0d5203ece0106a60de456480071d963b84070402d82ca0242007c791005a2afc0078193000a216448b87f8801f004400781ff11d2157c4998d19000900b655f80e9158e00b42af80a312aa255c181402d81d22b1c48b87411c7606b468d8ccd05be03045608a130f2207fc6738d5b00fa21641d1851119c2081c016850b0b16281457f8e51011e2b1c48b895512ae345a047ca550a9a1a2c5628e0106f2013c56480071d963b846668ce71ab606b473d820d02ee3bd477b89c708de261444d8c5b057d01f60478ac9080603a45638819122e1e445608a1303fe062c29f81d9022e0e240d385270b2625dc05980eb079201f415680b70b5606e422040b790321c8c0d985e880fb12ec15981ff10362b2403e853f031605cc030806f064a12fc14d8881016e2ac40aa83590e4503ae3118d20816707fc15a83b91a41023e0748ac71032245c6028ac1142602cc0478081155a1eb43098633071229ac47288df12ee062c07784070fe61f7c09183a30b1e287c43887dc816703a40598ac7122e21641d140b38f2207fc5608a1301d22b1c40c80b3122e144414c84bb07920ad411b843b01d6164c1048091088103be49980a481d707fc1c48489022d02ce0d6822b0e9202ca074c79101d2039203cc1ff159206841828079053103a62af800510b2245c3fc40e5835a07fc6b481f71592013c0948237053e06040c8840f029d038e48d89170c1d03761308d6881af1d1424a897a81ab1c74008821c815f1bf405740d39bd61482067c005158a0994037829110c60ab43688bde81670e2456e8c28814b1af4193409182d219f41ff4085913e0862038c46d1d96181c1a5883103a901561278ac0809b007c643889f0469011624b8828806b068419d401b97f209d2009c62100aa00d40d68837158a380400d8abf012221641a981ff002600740298cf91c76013c56480071d963b841bc81ad005a0382009cabf00260064026804f1592011441b801b010a24fc038809f01ce212204fcac507ce1b042dc83590dc20c1c07d814c812324cc4834085958a0f9c27380850b721b02029c525099501364368621189d00d6310803510da313a01ac055009a013c56480350816011441b8ac500a602440278ac900aa04b43fe409184fe0c24052853e80a720dc56286210036011402780130fc217fc0298005157e0dbc56486e1008203ec06e4035906e2b1401a8abe80e3001448d890a808b39ec51b8837158a0de4700801300aa06b400d8005157e2b0466686c51416027c04882df19ea36044a58625180e37ac1a98ac91dc21d8c2f88007099a32a46738ecb19c216ec3f0811d06f607fc3478c4b0a160a140228005123633fa022c0711c76149442d8277008a394462d80bb1a121742038cac9000e3b2c77080e0809b18840268ac100260ab4434886b0cd60d02026c933120d00c60e7844e8027004c41b8ac4802701540d685cf1a3634c41d681f900362afc1bc804d009e20dc4798ac91dc209040038ecb002633e410389491a9e0ea4313862101a6038412d8d691c75004e009862100e1004e1bb8055009a013c5648007035a346c67088f3048220dc7008ee11cf60de42e781f91a620014018895712aa2de47288741040e24244a48deb06a602cc6a7852518e638ec06b807b1ada004c153407190da033a018c01f003a013c5648837000a2afc0188c5b020e01c407b836f029900c600d8055009a1b3c41b80a301aa00141b78abf0062010406ec01901b903560d685cf1a36338447982411a62281c4a48d4f157e38041a98deb003a007c4c28377009e2b240038ecb1dc239ec1bc800509ce24fc5608a0b188a0bdc1868e5104e6312c6548b2d002602ea026c04f0c42001400d80e307ce2b240698c2f1c0224241a9804d00aa001c76584cd1dc20de40d685cf03f234c468d8cff06de24cc483806910da1cf417b80d5061a316c13989db195225246a780e10be62364300835a81c701540fc825b009e2b24157825681c339ec0028e510e821a2c7038bdd03f5035e2858ccc819f24cc48340b3800a2afc020801f12ae033c49989071216301c48d82ad068e0e9c05982fd05fe0e6a06ac32901ea0af2069c01b157e02c4149405580aa001200dc0050036015604487bb1165006e00d804f1591006e00c8abf0036034c02a853f03f2021c011828b04a6019436140d380aa2afc14a80e080ab) (ReplayFast.packedGroup 6 0x28e000834e813f000413340998002063204bc0010e3d02460008764811f000433f408b8002322a042c001116901f6000817a80f7000451d40798002199a039c00102d501c6000815c80c3000445940538002259a026c001156d010e0008124807f000408d4035800203f2016c00101e1006e00087d48033000406d401580020322007c001018d003600080c2801700045fd40078f1a000600a800b126600b44858919157e07fc000855f000e10341fc840f0822100c244863911d22b2429481cb120e010c47f800d03e60a8a006ccb9144e20bc3f383c3019611044f08d4117e60a0a003c0010abe24cc016890b07a22afc0ff800f035a001c29182d103b2363c3078d151591001e76580010abe002c49980150306003c6f5874f005a1d047288c5b000e06b473d8ac1058a1af450589010e6600343f28079070600647008379120e27e410a89e913da248c5ee81e501362fe400d8015157e24cc016890b058e0b345e4401b9c76015466b8e5900363b8401a83890149006e457834b001600042af8933005a242c1e88e7b009a05f411a8ac3003a0894327814c801b3b2c000855f157e060c6738d5b001a003c6f5801500161d3c000855f030606b462d82c5120233347658ce119ce312c0ff87411ca2001c68d8e7b0a7e09bc08b8e3b00da0e240458bf90db6006c0168c2e80372b14700837913f20154457834b003633345608ce1002a002c62587411ca2316c0078deb035a39ec65c857f12962e4c3eb807102c6185c3fa882280373b840fe817d10460b641f5400d95923b7c00d800d072e0b6a00dc6071cf6003c6f58007035a002c62d82c5002a1d3c68a837900de2f7444c8ce1199a35c456086bd1a3638ec036803f003500b600081ff0abe0b5c1678ac10c3e186c3358a0b005a1654700402d800e00543a0800f1bd6000400586210abe188c0ff81ad18b614441628d1b101603043e88d5b163e240401685251c76022c73d806d17f21b6c2918ecb080e2b0416b82cf071200d47708c8706962b244998a0b032a0de46708ccd19ce312c72889f900aa02140be882305b21ddc40a4035997210a2016c6210002157c31181ff0a222b0416b8407002a24cc2448117014a2b2429f4015800206b45638525005a188c3108507157e080c2af808d079e0cec09484f5002900b6563800b1266000455f835d006a07e400687e500e62b04005803503f22afc5638933035a00b42ff826909562a2c5e580dd182500b60308edf001e0de4005803503f2181c5638abf079e37ac3a78e3d1ca2316c0038001035a39ec6668075127201bc0298abf006a07e4563808d0a4a058401682e680a735a402986831b5e3b2c4bd8bdd17f222640be839d035501ce5628d7b0ae216dc5198833175e217c374816d014e231c47686970b12157c0e9400d8002157c072800d018a0a6a030cac7000209ba01ac1ff006a2afc56381ad00022b242018073001e0f3c04680610a4a14fc39a81d309d215646b480530cbe0964110801f00820c7c44a4035958e00045648403006a28845624073926621b4483400b957e000415b800a80df2404399807a80db2b1c71d8939013501560368ac680a3394406b400b957e0004430800b158e000403e400b80162e54562400b80162b0405f805107a20d5c0828b95017e07fc00084bf064a188442483ed011d014631089331215002e5608ac90fca01bc02a8b95000e003c6f5800100fa38ec49c8051064a157c3c4819100163b2c1bc8ac90c0e3b7c3a08e7b1c0227e41a98cd7012e2f7449d889917f232e4039406f958a01bc6bd85cd08b101e6420818e80ab06b468d80010abe060c67088f319ce2b0466682df0b7626d42858284800f000400381ad1a3618846ad81ff0abe068c2714007800206b40038abf19ce07fc2af80790122316c01881ad00022b0449a8ac507f6338449985ff0b0e316c1e48ccd080e13044858c4b1226246404c8935158a000425f84031266242c1e88c4b1582282c19285ff0b0e06b46668c5b1a36338402a85d11ab631bc5e28119013e241c16189ed0a7e185c0ab81170426205c1e98c1081331744564816712961e9c0f640979ca21a2a048cabf00f2001c560808f00020adc0d68d1b0159023e2ff80010abe1e2403e8861056e07fc1e4840712660dbc67f84c101ce122424281051232241c02180b110d227a4149834517960e2c347808f034a150c70a408f8a7202e42e24079957e0004563807900fb026406a4079835a07fc6b480010abe316c01886c10b7221bc09482428063333416a8d1b1a62173c0c18949042d004e5628e0101a5001e00380bf157d001e62d80010abe006459381ad1a3601544d740019582000455f801300620b1c16683cf035a07fc6b48277011a013c0d086bd14162b243468c4101be28ac01b873700f21984084810b0dd6156c2aa82f307021cbc0678ad504e20c1c0958a870e8e0df41998848800301f400981ff009e00c40d082a9001e2afc1e78277035a023429286bd14162b240038ecb1dc2356c6f5874f1a36316c6258a911456259405e89b51a1233ec56a883b12023804000407d957e00c41e781ad011a013c0d0852503fe2a4401b8cf88063004c0ff8abf1c76033c56a808f006201f40488149037a06ec6208cf88123004c71d8ad50552003c0678e0106a60de4673804f1dc2))) (q (q (ReplayFast.packedGroup 6 0x39ec17682b519022f7457081e50daa039a00bc2c112ed000655f886b001e006c603886901662164562886d00ba07cc00b8019158e38ec00e8021157e21b44358859001e21a40598c0700322b1c71d801d1dc22b245628e0106a639443a0868b0112006c00b805d1a36356c430823d0552090467d80d30136009455f8ac515da0c1c15881f300ae24cc0a98001016e0d9c12c825f0082078c1ed801e804b39ec1038bf900ee224401282f08043316c0108e01158a02246ad805d1a36202c060824119f6034c04d83531ca21d0434583d11cf62fe4448802900ce280c03b82d5199900a655f8ee103e601740418497001600a4384402181ee008404088290ac2104c20a8228805310b402440259406019a010cabf00ba07cc47a80f70082135a00fcb8b11e9007602e81f301aa022c1c481b51b1e2b140278abf1266022416881f3008a2b0407182931216000c31183b901b60ba415a8ddc80332afc562801b0166005c02e81f3079e14d417c876107ca2b04570834900c6167420a806b144e1582007c61b02b221a400783d11a2d003e55f8ac500ba07cc007837706e2182407e8abf002a00cc0f98ac5001e0ddc02e83710c12005c07c854301c22b242fd89330122065c0128abf02b200545628e0110b20d4c72883791bd602246ad803300ba346c43681f3001e0ddc1b88609002e03e42a180e11592147462d880b0182090467d8c73012617ec4998ee10032030c765837306ea34c41568869005200841648087059a007c55f8ac51c020d4c72883791bd6356c02e8d1b10da07cc2a180e11592147462d880b0182090467d8c7301263b2c15a82af0c7a25144c685b900ee27e44918051074a007429682310699007e0428d35131a0554689807713f2248c02883a5003e1f7c73d8d1703de0e1c5808047051a152c07384b50c75007e55f8ac51c0221641a98e5106f237ac76582c9059a0b0449980e11dc2251436a801f1cf602ea014c93301c22b242a1837706e218241b9837503e60f9c161860b029623dc15a82b304a216e404e80a107c200a455f80e11592052c161854303e6017432f8469158e112c464810080530d3409780ef119223641ca8362804b018c1b4822b15820b0c055860b029623dc046807d0896285c0ba8ac708860c3445488d880473b2c03c8cf91dc2031200fc9f113c227a44c881e7178e175a00ecabf0daa0b2416683c701c23b845648ecb1ca22b1471d8a031cb235dc06289e101a221bc4c8827f180232940214017957e0dcc1b8837506ee01740f982d11a6e0f9c1c485310a56001c04b834d0a86182c564400f957e00540198859158a21b402e81f3002e038404780a503320e243ec849d001e363c3078005115624cc485400f957e21b4070808f03321f64052815910b221a404481f300ba01e458d800f00e20014166886113e224cc21b84d9119616e43748645038e06a40f88d17123e248449284d30b4e20743e78b83014d005e55f808903e62b2400b801d001601c4002807f090e1224202826c803b2afc56282ad01ee2c6c7708ac9062e01340488199003a0bec05a898b059a0b2400f80411266036200fcabf15920ab40f9851d003e2c1c07681510b7209fc31c802b0051007e0f9851d0c120a4c49982fb03e6182c15a894516362afc0f9805d01fa07cc02e80911326070c4c58199032e077c166829715ea2a8200ecabf1d9637ac3a78ac506f23804044805d1a3607cc6ad8ae106920d1c28e84770076333462d800505aa01d4499807718e601bc4fc892300a20e9400e80cb1cf62fe200ec01d0586182c47b82b50b72232408082f6803b2afc15681f305260b2403f827f027e0c8c0a085b900b61ba402c82b50159005e0448ac5055a03dc7658ee1159234c46f5874f06f23944700805d0b9e346c6ad8017003e00940118307109233e44eb8c5b020603cc66682d500ea01dc639806f13f2248c02883a501fe035c0a18c811cf6039a00bcabf01122b1415680f7003a2afc56482ad158a01740f98041007636fc30480f90a8602a428e806305260e2416082c9126617ec166899100e6005c1848323027e02f4336805880e709fc3348bad16f900761a382fb163603ec00e893301b201cc005800510c20e1c6894101861a236207fcabf071201cc00583ae81b32afc0018b1b05f6022402e81f30122264c0e1898b0332065c16681df052e2a8404682290756001443080d881fb0e24039822a81f72afc02e81f30c1203e4054806305260e2468382c88153150c56481f300ba0b0c0a58af704aa11442248251056a02a4186860112662bd446c88c9158d03e655f81f300ba10f403d8ac681ef2afc56481f300ba0b4457388f511f201042b08d370ad60e2418b40f580a60012078c0050aae03be002849b158d03ae00a84e08113188404440d9844a193c06c40e996a22afa000c4250c0200040cf40e78002089a072c001055503860008472811300040444033800200ca06fc001037d0376000831a81b7000412540d78002123206ac00108fd03460008114819f000412240838002020a066c00102fd032e00083108193000411f40c7800229e2062c0010d65030e0008a8e817f00040fa40bd800207aa05cc0010f1502de00081e88167000425e4039800200e2058c00103b500260008008815b00040eb40a780020332052c00101a1) (ReplayFast.packedGroup 5 0x3745604005957e022402e81f30cbe0234000886d0902218c42c848508ea2b14001829f098a0f3c10882a511262ac417d801d158208ac56e838900f9000e55f808d01d2000a000c8630001000e55f81f300ba01146444001957e3804562886d011201740f9886b10d2216400780b3180e006c15c80011d96000c07080d5011e01e407c838900e206d45638e3d000a096c1e7853d10c227a4666813f18b601d40a080d300b6007423c847d0032062c474801105da2b8402c83231dbd000e55f80011d9621ac007886901662b14700885906a63944436808903e6356c5648ee1002e0f3c1e88e7b158e38ec3a0807b0016150c00f88610b4236b462382a907ce000c4998241047a33ec06980cd13c62b0c0ce8442803f2afc7658e7b158a38041a98e51079e38ec56387410d162f741e583d50112017468d8d5b18b624cc10f806919f6034c04d8bf9003e019c501807713b5007e7658c8703e603944dc83b900720a9415986a6802f2b24000886b001e006c603886901662b1443681f3003e0ddc1b8860901f2150c28e8c5b0042028c0da81af03622afc0058ac51c0221641a98e5106f237ac0448d5b00ba346c40580c1048233ec63980930a860dcc1b8837715923b2c69881f31582333450582d503ce01dc4fc892300a20e940118ac51c0221641a98e5106f237ac0448d5b00ba346c40580c1048233ec63980931d96333416a807713f2248c02883a500162b0450581e70e820dc41bb860906e60dd47708ac91a62173c4f48017157e24cc0f9805d0cbe08c41a683b90491005e71d8a031cb235dc6438017056a0abc13581430daa320401c88a50a31005e2a1837106ee07cc30580ad07ce005c2eb4023804a2afc3a08ee115923b2c6f58e5100ba173c68d81f31ab60abc15282b30286320445286fd1cb235dc01180c505e21274353853309bd0096305825307ce0194043801717521baa010cabf06e201741bb860901f2150c1b9837503e62b1c00280f1011a197c11789f113c227a4115834d07120ff430580ad03ce06c41f385d7002e2b0200fcabf1dc20004765800f180e0ae44358869016621647008ac510da022402e8d1b03e6356c58d801f157e2c6c00d80c3158a028c00581b5035e06dc4c881e705f62b841a3804715821bac499820f038a005c55189d513b21ab419b84fc803f2b1c71e8005011a21844f889e918b6202c060824119f6034c00c8cf30e120d0c17d80410c122b0402f822a803b2afc1e78cf30445006655f8ac51c020d4c72883791bd602246ad805d1a36218462d880b0182090467d8c73012634c42e781f308f211f40c5803111d20a7c16b814313f2)) (q (ReplayFast.packedGroup 4 0x356c7288741126611ac6258ce1131a00242c589b519f600147658053002a01e406180771dc215343458e7b19be04d45ee8deb158201b405883cd17f2280c50e8c8700ce31dc0638b2d10462c94624400580062b1c0448933000a07cc0008ac10d7a11ac004829d05660a9415a8cdf026a1fe40648b0b07a2244c0058abf092e0b440f9805d064a183c01e8d8f08320e2400380a515f1002e5628a65061e00d44dd40038002000c56280eb158100160008623120d000e55f8089000616fc1e7805d011a00040f980150132030c14e80090ff200dc43d800b158200bc01382cd15ba037c1e682930ec2027c0388233159228dc18388bd16a9000e000801500222afc0448001064a00345648ee11bd61d3c1bc805d1a3600146ad886118b607cc499846b131a01dc40580c1048233ec037873319c2000c7658e511a62173c56080b11c0227e44918051074a33340a18c81001d004634e8b1a801f37ac70085c907ba321c02e85cf1a36339c6ad8e7b01ce02bc62582d90602031a006c015144e0f34560400b957e2b045148915123a15b41af4005800200143118c0e800b2afc044805d03e603d414e823910c2033c21e80b9001a00b453a803f0b621b02000c005000228dc06e8ac0800b0014563800110c62b1425f8079159100160028001146e) (ReplayFast.packedGroup 2 0x8003158e00140038061052221040b7831c800f001c00280be800f0014044809500062b1c0298e3b1ab6017468d88f3136a33ec009804f1cf601dc5638ac51c020d4c71d804b06f237ac7708a0313f224ec5fc86db00aa020a002cabf0112017468d886118b6202c0608003158e38ec00081f319ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000820088400000000800090000000000000000440200018a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000820088400000000800090000000000000000440200018a0100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000820088400000000800090000000000000000440200018a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 59, 60, 77, 86, 90, 156, 159, 175, 210, 215, 219, 229, 235, 250] 0x4000820088400000000800090000000000000000440200018a0100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
