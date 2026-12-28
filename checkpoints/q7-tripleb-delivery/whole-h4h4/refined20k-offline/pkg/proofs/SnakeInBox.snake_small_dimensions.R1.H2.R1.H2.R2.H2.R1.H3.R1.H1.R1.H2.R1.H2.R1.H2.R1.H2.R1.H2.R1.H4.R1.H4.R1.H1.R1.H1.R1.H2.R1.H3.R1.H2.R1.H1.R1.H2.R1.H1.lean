import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021842c851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f81f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x1021f43d86d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c428831) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe35bf37c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a2444688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc39867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf05d9256)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f89d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x122814)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61cc31833) (leaf 0x1378be))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac738e3)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1298a2)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b452825) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10e18d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12689c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x128649276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5)) (.fork (leaf 0x1422744681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf85e925a)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235469895)) (.fork (leaf 0xe61ac31843) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61d439863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe65c5388)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdbdb024a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e43a869) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbcd722e2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023fc778df)) (.fork (leaf 0x1722644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3646b857)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf616c1d81b)) (.fork (leaf 0x14227c48821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x123896)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11a804)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2644b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xecdd2254)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3946686d)) (.fork (leaf 0x10d18f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4581300)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfbdf025c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c698c3)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394668c5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x128820)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x104139) (leaf 0xf61cc1d833)) (.fork (leaf 0x15629c51883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd95ab248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb9d6c236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x110a1f)) (.fork (leaf 0x1422644b889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf25dd256)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd1d9c244)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb1d5c2b6)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeadce252)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x4e01c)) (.fork (leaf 0x17a2744681d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12e8ac)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10c163) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c871) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xcdd94242)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1622b45588d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe75c738c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3746d8cb)) (.fork (leaf 0xe21b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x142854))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdcdb224a)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023f460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12d82a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15623c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd5da4246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xee5d53a8)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x108a0f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe25bd24e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3a473867)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc658523e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf23e2)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x102131) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021f43a86d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe45c124e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15629451883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd85a9248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb8d6a236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b817) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce1bc33847) (leaf 0x131832))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e821) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb0d5a2b2)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe9dcc252)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f44087d)) (.fork (leaf 0x10f1a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1da3ac668ad)) (.fork (leaf 0x11518d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7)) (.fork (leaf 0x17a2744a88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf95eb25a)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13466127c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x121892)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622b4558a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe6dc638a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdc5b124a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e434859) (leaf 0x125e44486))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722844c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1b435863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd4da2246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb4d62234)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xeddd4254)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11218f) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12781e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f80e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6604c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfc5f13e0)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b2354698c5)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe5dc4250)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xbe15c27847)) (.fork (leaf 0x1c62cc51883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12589a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x106a0b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbbd702de)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b22644b889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433849) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12a824)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe05b924c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5602c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef25c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xced96242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac728e3)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c698cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdd5b324a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbfd782ee)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c470881)) (.fork (leaf 0x1422744a88d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf75e725a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c63897)) (.fork (leaf 0x1d61b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1962ac45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12b826)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c436851) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023c4778d1)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe2dbe37a)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3a473867)) (.fork (leaf 0x104a07) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc758723e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2844f88f) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12f8ae)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c69893)) (.fork (leaf 0x1021842c821) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021f43d83d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114621440))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe3dc037e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1622b41882d)) (.fork (leaf 0x14e29451883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd7da8248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb8569236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf0dda256)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728c9)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x122894)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc738e3)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e440879)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f18d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdedb624c)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x85)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf8dea25a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba354698c5)) (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x19222424809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043f87d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x121812)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61d439853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xe6dc6250)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43a859) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbd5732e4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22644a889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf4de2258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3646b857)) (.fork (leaf 0x107169) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd45a1246)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb4561234)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xed5d3254)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3945686d)) (.fork (leaf 0x11018f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5d03a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfbdf03de)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c69893)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61d439863) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762b45582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1288a0)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x20230440841)) (.fork (leaf 0x1662ac51883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd9dac248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba56d236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722644b889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12c828)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd259d338)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb255d2b8)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeb5cf252)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13c848))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfadee25c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235462895)) (.fork (leaf 0x1ce1a433863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xda1341680d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda17426845) (leaf 0xce595242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc31853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728e3)) (.fork (leaf 0x1da2c4568ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2744a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe7dc8250)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb2362)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12d8aa)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c437851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x114a27)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe2dbe24e)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x102a03) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc6d8623e)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2844f897) (leaf 0x14b866))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f82e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c69893)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x760d419823) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c23746a8cd)) (.fork (leaf 0xee1d439863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe45c1380)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xea1cc1a833)) (.fork (leaf 0x16629451883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2744688b) (leaf 0x141852))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd8daa248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639471863)) (.fork (leaf 0xee1cc33857) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb956b236)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x10ea1b)) (.fork (leaf 0x13225c4a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf1ddc256)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce19c23827) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd159b244)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1141df)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb155b2b4)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xea5cd252)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1161a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b736c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x87)) (.fork (leaf 0x17a2744a81d) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12e82c)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea35469895)) (.fork (leaf 0x103163) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x720d419825) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xcd593242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe75c7250)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744680d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e434839) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d80a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22844c889) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd55a3246)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xee5d5254)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x10716f) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11318f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12789e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f88e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfcdf225c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1322240c809)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de39c53867)) (.fork (leaf 0x1021fc3783f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe65c5250)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xa213c2684b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021e43b839) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbc5712e0)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433829) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844f891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3b4758cb)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123816)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x115195) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12a8a4)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da394668ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x144681286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35462895)) (.fork (leaf 0x1ce19c31847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xcf597242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc31853) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x129822)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21bc3584f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12681c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc05792f0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf7de825a)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61bc35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12b8a6)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c434831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c638a7)) (.fork (leaf 0x10817b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2844f88f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfe5f525e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102e4928921123e248c0d586370c72280a204ce0f124e3842201c85310ae06aa200c319069d0e2e405838a87ff1b8436f83fd8f7a06821fcc8d1119e06821fbcc1518550fd613389f287e311bc1a641278cae193a090c121024e185a1f6ce43040a39121c8c75107210a7614e89ea87d735546b443e99b92080c6e543d79cca0f5a1f2c70913e10f66235834a876b0ed473743d7876a39b21e8c921123e280a1dcc4b7148e12b2134c9f304d2291413243b78cb606aa0b4c47902d10ed673482171cd50ebe30989ea874f1bb437581a0872f1ba437381a0872b17b44f443938d12253a0f1c1e313dd0e464f98767071f082c133426584ca27ca1c5c80903410e1e37189f6870b085c26d426f84de27ca1c1c4b113ed0df617582e503110c9617a832486f7075432a86850c9d0dd61378a4904d10dce0ee89ee868b235446b81a0868717c44f4433b908e0cea1a0c87b10e6280a0b8c17110520cee42481aa866717d44f4432585de0622191c4ad063b0de41bb818882e320940b8882886330d541ad81a2862f3a2c74d42a5854a331a18ac2a519890c4e1528cc286130a946604307854a32fa10ec21d17ad0c1610e8bd4860708745e94301843a2f4217fc21d179d0a161428bc885e70a145e342ed850a2f12170c28517850b7e1428bc0852f0a5c5d542dd852e2ea216dc297174d0b6614b8ba485af0a5c5d142d580162e6a14cc29916910b4e14c8b46857f0a645a242b985322d0a087c10f16510a1e1438b18856f0a1c58b429385262c2a124c2931611088657d822104922bb215ac22115d10ace4f387a48563279c2b5415993c2056204cc9e50131021e4f08086855f0dcc0c442ad859e0d1a154c62d0c5e280a153ccdd05a2337a152ccbb000232f2150c1d913dd058e4f2825902c50a7e59085ab16450a762e289f0852f2e7c0ea8ba0850b2ef45df82598ce227c2125cbad14722eba123cbd917b606660cc89ee843b2f2c0ed8bcc84372e2c5c48b5f14662d82005c00b170a2dd2005c29d053e0a645a5824d167a0a5c5968287163e0a1410e82470496096410d800b1d323a5c557400b80162af210dc21b1595096612c8ad48497092c5714247848e2bca10ec21d16050a161428b10853f2d345ae429d853209340878b7116e62d7c5b08b4d16b22d2459d8b2916422894591422184422b5c0e28ad88443088456d4299967e075c5a0424d821e0a5c595410f85320a74126824904422bf457f8af715d62bb45738adb021e2b6214ec29316190a661438b1a852f0a5c1498285161d0a5e1438b1c85272c140018b06850f2c4c0e38b14850b08741268b00843b091c10e8af0848f092c1238ae0849709641258ad284b309641428e971d2a2ab2142c00b1575096610d8ac8849b08741248aee843b091c10e8ade848f092c1238ad08497092c1268e951d262aaa126c00b1571092e10d8ac6849308741108adc843b091c10e8ace848f091c1248e931d222aa2124c00b156d091e10d8ac4844308745668221048e3a3c7468aa4848f002c559422184362b0210ec21d04423a447478aa68443002c55a421d9586086e4f28abe8017278455840098012299c00542198012299400542178012298c00542058012298400542038012296c00540078012292c0054005800a284c00341db800a284400341d7800a283c0034003800a283400340018002282c00141d58002282400141c78002281c00141c58002281400141ab93ce278c4ff41a393ca27844fe41a193c6279c4fd418993c227944fc4179801627740044177939a002a0bac9c3001505ce3da800682e31ecc003416f8f5e001a0a6c7ad000d052e3d5800682931e1c00141478f0a000a0a2c7830005050e3be800a82831dec005413f8cf6001a098c673000d04be3238002825b1914001412b8bae001a094c5d5000d049e2e78006824b172c00341238b92001a090c5c7000d047e2c88002823b160c003411b8b02001a08cc57f000d045e2bd8006822b15e400341138a7a000a088c53b0005043e2998002821b001c29880048217001c29780048213001c2968004820f001c2958004820b001c29480048207001c293800481fb000c292800081cb000c291800081c7000c290800081b7000c28e8000819b000c28d80008197002428c800a8193002428b800a818f002428a800a818b0024289800a8173143c00440b78a1a002205ac509001102ce2818008815f140400440ad89a60022055c4d1001102a623f8008814f11ec00440a587fa0022051c2df0009028616e8004813f0b64002409d85a6001204bc2b70001025615a800081270ac4000408f855e0002045c2ad000102260bc800480ef05d4002407582e60012039c171000901c60b7800480db0534000406b82920002034c1470001019e057800480cb02b4002406381560012030c0a900090176053800480b30294002405781460012029c0a10009014604f8004809f0274002404d80ee0002025c075000101260368004806701ac002403180d20012017c067000900b60328004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x335417644d599a60bb2269cccf05c10a9e18384d309aa33341538ce089ab135467744d389a633f2152cc9d05490b6664d82d88573326415c4501992e0ae226bcc93056d0c1e2bb830709ae32442808ca289af135c658457798f615ce6328571989e15be61c856d985215ae60982ff97fe0b7e1238bea85af2e3c14f4247899e091c17f82df17622e3416b4247848e2f72267cb79062f2d3c5b1424995ce0922169cae504910a6618b829905a63a0214cc2991d110c5e18b84cf05a639fa267c2991d0d0fb61f68e41099e38da1f6c3ed1c95136626c8e3f099e38d226cc3ed1c9112c62588e3d099e38ca258c3ed1c8d0c5618a84d11b8d0c561f48dd486270c4c2688dc486270fa46e94309861213446e0430987d2373a181c30306120a9c674430989aa33da181c4d31a090c061808303054e339a181c4d519e90c062698d0285db0bb418082a719c90c0626a8cf285db134c68042e185c20bb41538ce285db135467842e189a633fa152c2a505c2140465542e189ae32e216cc31505b2140465442d989ae32da15cc3130572140465342b989ae32d215bc309056e140465242b789ae32ca15ac2b506060a4c5da82ec856b091c5f0429f853e0c0417082d917650a7e1238bde84930ae4258829f056e092415a84d88aab155402189e88ad336b443f8daa864727dc263832289df36046c1849309dd15960e385990b25158e0e385a10b2501e60e3807f00f10be600082f888c31e744cb8826824f0754093441f88c227da205c91f1242107c205414f83aa06440b0814e8ac3071c2c9455f80c2013c1ce455d80a201941ce426b93d217bc5378332837727cc1fa8a3f04d506e64f681b9146e06ea090c12113d502c60eb80b0896b12d44fb44ad895a27da2adc70713e1156638189f08aa71c144f845518e0227c22a5c2171389141e00287ba8433086428345498bda27a22a2c5ef13d1150e39e89f28a7f1ce44f94099853a026215dc001057514f610188b68a7707540a7440584061012194c1c700f103d607a89e881ff03fc4f440f781ee27a207cc0f913d1071619489f48057071401541df83be27ba193c32713e90b8e00282e282f7076c0bd4483840a120a0dfc1bf13d914e60dc89ec80df000c03741b5836a27b20dec1bd13d90aae0ea864e800f001c1554331866227d2197c32f13e90cae19589f48a6f1af44f645358d6e27b2299c219139d14c64c589f6801300244ea452f930627da296c98d13ed14ae4c289f6895f12bc4fb452984d627ca136c26d13e50dd61ba89f28a4f185c4f54525838e164a291c61313d5144630c89ea885b18544f5442b8e7627ca16dc73713e50afe0048510808b10ac2168a008087011402189f50ab227b2149c2db057e2e4c5ca821b16ea2dec5b28b4d05250afe15f85230a4a0afc5a6829316ce2d3c15c84b1053e0adc12484d9056a2b9450c8ae68a4b0afc5b08b65169a0a4a291cb5f16ca2d341494521991e114c64641b7836e27b228fc9f713661b8c248451d93d21d2c2d483428a372a3c435408793d216ac0434519929e2a4226cc4d915f112fe25f8e5e8a2f12fc72e42bf857e2e0214fc29f164912c62588b328a2b25d44a7404993ea00fc024832a8a2738e44bc8e3a8a1f34c41ae8d328a1b318438a8c628a1736044258d828a13318438d8c628a0b22744f5450393ea0ca404f832a8a0332841b68c9e89df213c50144ed853a13ae37f89f0865b0cb44fa44e793ea0cc450b832c83c307844f744e3868221aa07dc9e901fe285c07d44db88d6060c22543b98d0a1a340d0436d93e21de44f542d593e60a041fa426793e60a0413382150426062214bc3b913ed0a160c683f4849b27b40ab8289036d092e34786910341055e0ab866113d908763fb87f30341043e698836d1a65002e12584db043a0a141438bbb052e002c5a6810f16aa0b5410d8b6880170b5410d824d16da2e0c0058b9c89b7091c5f2424b97f22fdc26d8be704962fa226dc287176e0bcc18282dd848e2f8a143c2dd09b60afc5c18287049a2dba26dcb99057e2dfc5ba42bf850e2dac5a6829384422d42143c221021e2d5a110c2bf09b6138c143829309b20882271c29f164d136e2588b3489b327bc57b805f15e9135e6568007195d1356675800519d9134e67c87ca89a336ec1f98dbc899f133c71889711c5d133e4fa84cf1c5e25cc71844cf93da38bc22e8e30897f396c23d8e5885a739ec10c8e7c85333a0c0048e84849b043c5ad82990962093459c410f85a612fc14f810e897f12c459b429f96420a7c4f480851645091e5ec824713e61a4c5ed44b7810221f44f444b382be07940f0424598c2091463144b1965e0a74598427f97122e2c320863b03550776646827f191d07664f781d900e6077217cc2c905f20aea255c9f70fea1182254c8eb151623b2249cd8110aa360a248c9f713062a544c542af86de0aba244c06700c208b2242c4b313ed12064fb89b1119a260a23fc9ed031a11540dc447d918623140d0419983321a2c4f9447b933612fc4fb446993d6185421284678c3e06aa230c99711762632229c755051a27b2227c44d08a22802224c5f313d1111e4f68183088b27b40aa81e5037910f605d80bf031110e62098411031110d61f98350885f1f743f381aa884f20a4545882a884b27ac30a81230c25107e31e863f1405) (ReplayFast.packedGroup 6 0x27cc1368a3104dd1b664aa895b14051b5e358840514011b1e630824318c500f64fa835b007a0cba362c6e313e11b0e4f9827b03751b065c5862517111afe0ab865f04651af645d85f511d91aee3c988f08d73102470c46b78f3206aa35ac04304922ff417f46b386561ac61ab835914011ab618c82c506a11aa668e8d3f1a821a9e2878d251a0e3442352cc0f03da1b1c4f646a3876a15462c383d70d3113ae2a88a7f09d508863b786e10441163e1f98346801709242c786a317f61a8434b800a8d470ad400546a183da2f9a169cdd711a63762124cbad02ae2eba021c04304921554169404393da1a84124804313d2155c16946a193ea0b4c02382488d3339e414c469785260a1a349c5bd0a491196232844a806b062c01a468d90ae208a345cd1d1a490f7e1ef83cc87e30b3c1f84687853a170c1ce4683936623344c7468187e622741d146738ce624621bdc1a107f219bc1bd467f9182263a01ac0350055045e29381170a4519f64f4861f0a9e18a453685448cf718843118a028c5318a44f446798f3a16a4412467794de20b22dbc9eb0c3a16dc29345618b7a1582165c2cb057519d601c802a80f7024403d467382de244231dcd511ace35e431d467187562802333c5c30e150d8e1b181a283ef303c0fb8c108ccb318438f8c628cc7306c14fcbfd099908862de84ea8437088410d829e8cc32ff415a89ef183a307c0f68c0517ce0a4a021c2d30086092232acd3b0c9f3444692464d981e1b1460841ed981e07b4608464b9b020ecc6c146499bde380a323cc37187d154e630872318c5100e6c084031b0504e609c81a28263154c09884ea8c8b04cc003420985fa0bdc0c44207840e08240c4463b8b9a08a42e78da30ba20c4c31d464397162e2409ec137027a068a320cd650c7f35e46c7407b80f60ca231eccc90f3a332a29bc1c7031114d602d85ea823b14d408e85368c7717546f186350c7337cc31bce071c3118d62ee84d1076a161c16e83d7060918ce38881aa8c5f0a6c500462d987e315209fc8e7027e23ba314c54f0c3e1122313c95d117217fa30dc79b1352209230cc45f0895185e4f485a90ebe152213bc9f304ee0a541ba46158b8626ec27545a393d218742d183428bff17d42ff40c1817a03040c4461393ea115402081c48c2327b428185df0a71183e16d8a7b0a8518364f4840b0bea1534135460b82a6058429d460982a605f429d460793d21d2c30e85a311060d0a092c1250252149a302c683024d180e4f485a50c3a0d0a300c9e910fa169430e8751068517fe47788ed0f2e19740d5417391da05cc47345fd917a22fc0d045fb8e9217de344874087cb0f9453c85528beb248c49281aa8be716c42b245ab8b5627a22f8c9ed03d217b601f81b88bd700d40608181005501a60358069095917a63b789f08bcf05fc0c282da8bcb103c20681888bc306d451d81b68bbf07940f481a28b1b27b41448153036d160e4fb8997118214aa0cdc037033600aa176c87f10f221f44fa89e908aa010419542299b2235d46ac8d608107020c1218228857315ac2cb8c6d0ae20a9464082b909a6168462c82ed1a2615cc2da8c6f09ae34f42bb83eb190a35446b182d9060234546948d3f1aa635942e48d7b0b9e363c2e88da30baa0c4c2ee8de3076a37cc1798e07053238641eb84d10b0d16066f58e04861337746d883088aff361c6cd457d9aba35da2bdcd5d1ae115de69b8d4c854f0a9c69045739a1a348226bcd0d1a4d0bb626b82ec89a7135c269457198ce31f22b7cc67190515b61fd8c508ad730ec62844fd9876315a17fc2ff1855091e1238c0689f72fb460344cf848e3002266cbed18010c1e18385831ae50c1e17085811abd0b8615b857f1a9d0ade15b857d1a710ade153857b1a450a9e15382b705c20c1c66842a7854e343a15bc4bf056e15dc64a44bf88f215cc63f447988ee15c4634447787f615bc62943fb87f615b461e43fb85fe15ac61642ff85be0bfc60b42df848e0b7c601424785ae091c5f742a3937e1ea20b6c2a302d903661fd80d8886711e423b431788f210ca04dc4cd0135059e27e816682b713ec0ad42218442163214fc22116f60a7c2678b9085af088416b831716f90fb61f684be8b0b161425f458987da16222eec5850b11176e7068e1e8bb3382c70f45d79c1a38722eace0b1c39174e6f28df88ba337946fb45cf9b4e0c522e6cd7f1b29172e6be8d948b9335fc6c945c79afa364a2e2cd551ad516ee6ab8d6a8b73355c6b445b59a5a350a2d7cd2f1a8516b66968d448b4f34bc6a245a1860634622bcc5791a350a9664482a48b37322c152459998be31ca2cbcc5d18e5165662f8c748b2730cc6234591986a3122005c00b1845163e0058c208b1b2dec16b42218b1a08845a9458d969e2d9a14cce7305310c16738829885e739cc73b42dd9ce239da143c28718150ad61438c0880170a1c0058c0c85270ad45f842878b1a0b7418282f305260a1c5dc458d856a2fd22c5c2b517e50a6673a8298876b399c1da44bf9cae12fa2c4ce55097d145e72985168b0f394428b43ed9c5a0fb22c2ce2b07d9136671484d889a3389c26c44b19c4612c218acdb906290c4e6db831287d336d41f484d11b850fa61f48dd08b07356c2c0cd4b0aff34d42becd1f0af70a9c685430399b20c0a2bcccdb06050c0666b830085db))) (q (ReplayFast.packedGroup 6 0x1e0c2a8c3f3113a35b42e38d590b1635942e884090aa11e0e52c87f910fa21aa129c26304a618ec3bf89f10afe1dbc4f54781809e014c117477f93d2020407d477d8f921f1c244477b9b161de636d8d9f07d11dd63a8842a8d731ae44f889eb13e61dbc16d87738f921f1c244436b86260b346f980b30db60fa41b58d9e8ed3122416d43679a3a379c18486c703ba30dc43c83668a3734746f38b4d06121b1c0ee8c371a92365c28d886b06cf27d4684887d0a1e34545b085b51a521ad41f584fd0b8e31ac2c58c810ba2140423c8d1106cd1d3e120823914011ae634489f283f3303c0fc8c108d330184033822e8c770164031822e8bb727a41a18a69089115fe344875109121d022a8cd811cc235b41cd8d79059e363c6fd863a8a4327d43e586b10661122637086df034103be5af8b6100c603bc11743679bce3474354850f1a4a354c69d8d651aa235e46b08d8f1aea368c6c583131b3e0b341f48df30db602ca0eec52103ba27ca184c021003e190c4f486c113d502ce6f38def1c12176c2ee83b50d320f5c2c386b909a1017636384a5184a30dc2c98a590ff2352424b8e611b2e129c727848d0912360402e8be70dd62d3462585970e761d3c5c4876913e631e427981dd04f60a947108b5f05ae18d427d8663186230bc6218c3f18b21c8462a8c8518d60b6464083010a0215e423c8d171a3a34a43e085a70d5227d46848d530a1e34442dd8d251a7635446b385c90b1602cc3fc8d490dd62e2416b84fb0cc630bc61f8c5518d6320428084791a22349469d8d5113d622746b68b751af21ad46ac8d8f0ad635846d185711aea0c4c2698d8b059a15cc6cf85d30aee0fa42bd86db0afe37d41848550816721ac25b876913e61294246873b0e9e1f0463c8c4b00ba2f9c24486c7045a09045a6827b16be29643fc84f303ba30dc2528c2513d2388413984e90166360424b8e611b2e129c727836710fa21aa1b3cb8905ae18d46188c4318b21bac27d8663185e30fc3908c8505b20c0462a8c6b1902140423c8d171a12344469586a90b26165c15285790b4e1fe46a48d530b7627d42878d1d1a4a34ec6a88d670b92162c4f5889d1ada2dd46bc86b51ab2363c2b58da30ae20c4c26982cd0ba60d9a3b4c4a5091a1cec02e825313da27c439d868908a51d3e02c874e8ec71dbc4f54759934614ca229c9f308a610ae2158a850a7d0dae6c58d590af90d9e68e85731a7a35446b08d751b16367c1f486db1bea1544184857f0af615dc6988d3306ce0dac50047558afe0c221c4c3891ad915466f88e090bb6379c2ee8581076a386c2a8411393e61f1c3e4875b03421b7c29f405d894a12343fc811300ba08c413c828d0eaa1d8c4f8475580ba08c414682790eb21d6c4f94113894a123411589f1051a09e44f9811313e208ac14489e904f227cc2ce86e10d2627aa089c755150a1b7c21581130f8e06823b1c9f30dc21d522a8c4d10aa11d6e3e3824a8eb327cc215853f150a27c21fec7c307f91d564f985430ede27aa3a7c06304591d364fb84af14ae12d23a4c9f30ed21d1c2a1474393da06fc50d81bc83172d343304187830e062c0c4473f9b02192c39ec0a103451cee115805d04611ce64f88c4b0a1a1cd662a8c6a8e5f168464285b505b20fac18085c71a2a162c69485d11a7e17546a985dd1aca0ed46bc86991b1e0f5c6d1858706261ca62688639859a18e2259c4b313dd1c8e4f48041051203d238cc8030b821492284cc6118c614243928a02833f067c00682f5006e1c62390cc711896315238ec26d145a099238dc34d149a0d2a20fc9b1083d1c660c4843d00551c5e332855303551c5663c826318ed08064f682810a7107fe0ff82011401140e1ed8a008093140c02481a28e230b346f9470b8b4a06aa384c15711c91c1e4da898e8e0b16743c981a0873b0e7c526839c8e07265c45d86fa8b571d2c2d48548810b02142d5470193da115437846ff8406280237ec43510d51bee4748a7511dd1be637189b3131d1bde42b85f50deb000c1d681a28de301040db46ed90a606aa1b4c36914011a5e4d9852e81f303dc02c80f888cf18742334677836e01dc29c451193d610b453885108cc3086c5ba463b9b46175418985dd059a0ed46f986991c0e0f5c70c84d10b0d077e4f7815f03ca077a2b4c1db0355144e33b88268493092434b42d38a2615a41698d411aa634ec31d429384922ff44f789ed17d207b41498c05183118d612486608b9f144c31a45858a2616122c5c5690b9d0c261698569061112c628984b087d315a41f444d58492162a269c63d09a511e631e84d480870924021847919050c0631e83008b4318f42d042b584920ad2375c2490525091e0218249048d0a1e1248286854f010c124863d054d0b86124863d00860b822b6c249008615b223bc249008611da183c0430c7a092418342b78086092431e82b71a99133e0218249099d12fe1248043097d1b76021824908f231f217fc24900860bfa16fc24900860b7a16bc24900860b5a10dc2490086086a15cc2d30c7a144c2b482b887f7092402183fb18ad164e00585928b23002c2c845dd8a2617721f6c51307d91626289858889b3144c26c44d18a2613422e9c2d30ba5174616985d0862715a418943158ad236a418a46db85a63782166c2d31bc506561668398832306440ca818884df) (q (ReplayFast.packedGroup 6 0xe5a295c9970a5516562ca8c4b18b1174e27984390959174613d85bb841609c2157c011002e0abc16483e7073114ae4fb852b150e14b2290cb75169a086a280c9f5089e1aca18ac7c10a410b3618a82cc88f30c542e843e98a0211e215ac2b518390a1e1438c1e859b0b342e9430387d2361c6d04301860218f41818d1a8b330c0468b4473860234521f4c3e90db50c4e6d2831285c3033c170429188e627ba146c28d13da0a443b389e885af041416b42cb802a0b2a2c5c9f7041a1a5a2bcc3e707e6125a2a8c76b0c4210b228dc17d0c15066e17a819a816703f405944fb8e3a27ca01ac0bf0069088611089f089d7183c4f944b78d4a3042253c4d509f50dd61b6876f06e9125e43e886a891b13ac4f8443b8f921f1c0d043d9936214b20b9c99702e50e364fb8439095d0e264fb84f3095d0e166d1831286f7016c015436b88b6086213ec27d04e62802165c5e505950d9e46089970a590b86068818885af17d432e88e884a7196415542498d620cc20eec9f709ea12120d8c9a70a6506a6105827b045d03be0d080b381c6036c367837a80bb162c2e8402593de017405989ed02a60c743e580b313da016c0c080ef0022017405989ed02a606a421e8b5f0f8200944fa41a983ba30dc2528c25016606c46188c4314b227b45f4805d0ff206a412481ed183230bc61f8c5b0e421c5464282d90d8e164c2cc859b060215e44358d1d1bce123451b86990f02352424b8d97094e393c4f989eb13e2312c3b78c5518d632046ac850108f2345c69485a70d520fac6a987730aa20b6c4a38e2081df19d412940258a1e077438a86c7186e12946128a59061202cc4f68be900ba1fe40d4824903da30646178c3f17fa2d3416b84cd07ee13f46358c810a0211e468e81b11862310c62d8721190a0b641808d171a521aa42c985990b3615e42d38d491aa616ec012818110d6016c1f9848d146e1a643c081571b2e129c72784970f8234246888d251a7635440778e210f9627b424b848d09ca13741ec843b128624d41ac83570a7212a40f38a010482249c1c240ef9bce192c6b385c90b16174418486c703ba30dc730855101de2ddc62582e084a71f044fa424f8f8227d2124c6eb169a13ec10d8b7483632fa412486eb13da307460f81ed17f630120d7c2df05fe0fdc0f68bfa83531294246805d016627b451b863b10fe12dc43e872310f227d2077cde706d502ce4f58a590d7213cc3e089f50a1e347468481dd094a123424b87c90f8e094c63c8c37184a2d3418480b300b203bc16b86351862310c26a863b04f22f9c27d8663185e30fc62d8721190a0b641808d151a5234fc36385930b320a942d085b50ff235246a985bb04f627a402880651c42379c6cb84a71c9e154443e886a80bf017c4f740b3894a123424b86b909e629643e487c70f8227d41298c790a1e34243e58d1d1c4213a42708de7169a017436381dd184a30dc2c987f91a9239846cb84a71c9e02cc127818b0f021a6426a86351b0230c46218599054a16842da81af13d602cc0138d1d14b21ae427987c113ea143c68484a5091a125c3e487c704a631e40ee86c7184a30dc2c9818b0c6a30c46218599054a16842da824f0d32360426a87810f96388427484e11bce2d3418487f91a9239846cb84a71c9e2dd40d886b90316093c02e878303520c720d8c9e916c20204123822f048208e462586b118b231bc64282d9060234546948d3f1aa616ec2a8886b10fe1c8c5f38663185e356461f851b1ada0e241c68351144227ba0d7c9eb06ce34744fa850f1a1207743638c25186e164c0c586351862310c2cc82a50b4216d426a86990f022d3418487f91a92365c0a981af036606c4607831d017e2dd45af82471ab230641f58c2f187e316c3908c8505b20c0468a8d291a7e354c2a8886b10fe12dc195822f06b20d5c3a7436797ce1e0c27d866313d230bc0408c3f045e2dd462d8721048208e464286b105b20c0468a8d291a7e354c2dd855110d635641b38d6d07120e341a7436b9ac635ec6c78da306d506a60a98be68167129424684970d7213cc52c87c90f8e1f044fa825318f2143c6848e21094e393c0d4827904f62f9c5af80b314b21fe435c81a904f627a44f5889d10fa21aa059c64b1bce365c3fc8d491a3a077461b8c250c6a30c46218b4d06120b5c37584fb0cc630bc61f8c5b0e42321416c83011a2a34a469f8d531ab2359436385930b320a942d085b50b7617242c585d11cc235b46bc8d8f1b460c4c1668df301661b6c1f48d9f1b1635d46b08d511a76349468884790a0232046358c4b18a906a63e089f50f962d3402e877f13d606a44f584a5091a1a6452c86b909e61f044fa877f0f02125c3e487c704a631e42878d091a3a38846f38b4d00ba1b1c0ee8c25186e164c3fc8d491b2e129c7278b750436135431a8c311886166415285a10b6a1e0c5f38153035e0c74607805b17f6301460c8c2f187e316c3908c8505b20c0468a8d291a7e354c2dd855110fa21aa0d4c78502a606a433a831c8f0b2f9c3c1821b16e915466c085508f07347452c86b909e61f044fa850f1a12129424684970f921f1c1298c7903ba1b1c6128c370b2618d46188c430b320a942d085b509aa1a646c087811c42379c3fc8d491b2e129c72784fb0cc630bc61f8c5b0e42321416c83011a2a34a469f8d530b76) (ReplayFast.packedGroup 6 0x2142d4822c8c3716a430d482b8c960eb40d1482992be198a1d6cd81075a360a40cc20f103118f670c8e030c7a100237acd811b06192c37a8402904f16742b047cd8f321f3235cc6b902e11a362d2868c90470a343a883a6903b318411f8c629033054c29d480b83ae06aa230c24308c20d0a404c3190672015a403c5db0892155c0db427584ea27ca402cd810752360a2c1c583034109d613a829504d91f561e783de805727d401c802b067e0cb2018cb89061200c40d14785863a0be22c3c58707ad1e0e3f4889d092d1b9614682790a7d16e63c187d50b7118e63c187d50c7106be3728b4d035d0b4e3c187d505a51ad63728b4d0d69173e3ea85ce8aef1e0c2bb4043969a1b9402145c58f0617121f5c78307d5091e5a68246854f2d3437282a68adb2d34372856c88ef2d343728476860f1e0c3728b4d0f0a0c1a267cb4d099d12fe5a686e5097d1b765a686e50db90bfe5a686e505fd0b7e5a682de84372d3410d42b98faa1e0c15c43f78dca0fda1fdc6e5169a0fea2c9c6e50b25002e372800b186631221dac7d507690f5e3ea83d68fff1e0c6a8470f8dca30c2351c6e5185d19de3c18d528c670a0c0f381bc8c37223430d458387f219bc4884249879e092228ec70f0c65144e2d4874b13ea119c199851d008e118644981c4856f1b943c18b4d1a3a0ada200c7d50b121a8a1d3c9ed02aa1d0c044823081bf096c2f482da81bb27dc14b820f0639012612f825b0b06012406e87ff0a75037612f825100921bc4131825b017e160c40287f50f8e1f241d388c1132e263c3f587cb087a0c74165879d11fa23ba024c25f04a2098c12d80c3017602fc06e8583100a1fd43e387c9074e23044cb898f01be1fac3e089f50f960b3c0ab804902ae23f4254895f02a627b2024c43d063a0b2c3ce82bd11ce11744af8935126624bc4f680410cee080423088330802257c43f887d009203d2200c86b07e6015c0d1802d080111863ce8461105a144c042887f01e920164fb83230e9a131c23d87ff100a14ea384c1570e1120160ab82cf02a627b44af880508de27ba402c429124e22e4476470991d22a7438447ff82c227ba3fdcc6d186e15aa024c9ed08ba257433b820113ea0df40e28049011e157a3f8c45d0a711bc64ae86f113e9160e05f80bb0bca160c00080bf017617944fb87c9074e1faa2c1c43d03aa160a378c45d12be1bc44f6458393ee1f243e3838b074e160a3f5c9f70fea160a3f3c6e5169a133c1fb86a105fd1f5e11d8a008adf15ac265c56f07d1037606e89f7118203544f840df8d8a132a06ec0df01ba02fc05d825b04c61f5c2f284c713de12d41918161029e055c23d84c70f8227d4167846f0852249c45c88ed11d211743ce81c50fcb293c19347e387e622741cd47e18a4e1f7e2de843a8fbb27d40d18319057a0cba3edc95f129d17ee3b786cd0bf51f661f782be8faf265c3fa89f10dc61a0a362c4c70d8a27da200c94f152210044fa47d593e239844de8e628b231b9461885908fa7316c390454386da095c2a14243868629ac199423f848608fc0d147d1830a27ba372cc25184e083610689f30dca27c2397ce151aea380c6c5872e8f9f1c4470347cd924623ba2aac57109a5011e2aa804713d91f1649186fa838305540e047c3969a27ac5ba86c105bd19865a686608f7f11cc69447bd8f7e1f140d047bb92ba23ba3dcc31904721ac23dbc8231526209a3dac2c307de0d42382c5130e0a109a0a7c5e5029d0aae34782aa8f67245c5468918850b055c473403393e609e44f9820b050900c6018803306591ace22483430bb6011c14681b6879f0f3c3594569875a214c2b447b187d231ac640473d8112068a397c7791bdd0fa63c283e889a71e1426942d98f0a0b622cdc7850b350a963c282a4854f1e1415342b78f0a0ada15cc78505711c1e32e84668ad315a40d1445d92e211744fa42c185820aea340c3f30d02015c39e43ff8f860ffa31cc785188a165462c82a50c8e1cba026c8010e0d012e025804d073114c603a81a280af0e8c02b83988997131c26585308b73344469587af0b4e354c2dc8d650b8e35e402e8d8f0baa0e1431c85ce8f5f34ac35447ad8e961d023d5c50b1ad9191e63787210a1a191a3d4c66f13e11e9e22b84a88d93303c3648c10843312f410c47a5903a206c473445788ae25c44fa436392222a6c489410f9a6234cc08783628f471d143a98a028f2b00140d547918c761dfa385c36d04d905c638581708d73211c35c442f9a6210bc699478f87ba140a3c6c66f05551e2e33782aa8da71b4c3414437852210dc4a7445d88ba257c4f6469793d21a5c53486028f1327dc46080d48f0f27c44d787130ab11e16647828d19190a1e1438bfd18091e0e6a487f91a8d18c64728a9b11cd028616183a301420d3a315c62b0c6206aa134c36d0bd209a23b9c5c3022d1dae0f581e714011d9e2ce85248e9f35e47038d8f070a1c4238ecbe9094e27b460c8c1b03da2fec26640099372002238ac9bd098e2442381c76f0a4d17de3b785f68db71de46c58d8d0a1635b42bd46bd93e609ec21e83f48d731e6428946b788ce1442359c3d314011a964f9827b01860fd234bc9e90b4a18742244663932e17d435e87030cb61ada31ece1509b118d603582e081ab1fd4295409b81360352307cc61047e318a305c7c70f92)))) (q (q (ReplayFast.packedGroup 6 0x5540df40b98f8227cc4f680b902fe27ba0e7c31d0b0502e63e589f3006227b4171820b05aa02fc27d80b913ea010445c89ef08c609d40e789f10402128422d81530a060c7415d85828a0727d4358850285c71f044f788b913e20b8c72782ba85c7342463c8be90dd60a1c2c8870f13da148438e86a3188a165415285a11a3a27d428785b513e2312c62c8647190a0b642398d291a7e19dc2e289f303da13d46cb8e2105c61ffc32a83e919020cc41fb8bfd0999223e1f9833d10d621fc10c488b989627c44fa850f1a3a10244f688b91a120a246b68be90dd60a1c38785911c421d0c0f281ff0576393c6ac86388a07140c10c46d18da21a4a0ffcd811b0620ac1d883a903fd22263708826910f1174254487593da0b840a984a090e30fdc6204395810a0e52335ce2105c619ac727486987ee15aa404cd8b0ff736046c1864b0ad10b8e6fd8de708120b8a28bc4b107af145c1eb47679a2634922b4c8570ad118de6ba85719a761ffc6b042af855e0b8228fc79b0f7512864f6827902fe1d0a1e3c45b14010eee1618355069d00c64f889e900620eec43e886b078d100640e80050e2d0f1e45c829113d61f243e384890ede227c44b8827049610ec4a787410cde1d1c3b843bb8f8200c44f788b913e237ec71084090576393c330871d0d4627c45f486eb050e1c3c6228c4b18b2191c63c8c8505b2342423989f50b2216542cd830113da07b46cb8d1d0a1e16d46948d3f0cee17141dd83f718820c5464083e90caa1ffc6f382e28787055418c43bf989627c45af89e913d62dd411686c10dba15c42868c36877719845f48bfd09990cfe64088708663310418a432987d23104640831598961ce462a87fa85c735b46b38224857726cc3058997131d0a2e64083e88507068c18c82e284df0fdc6208c54834b27d40d2815510120cb2124c9f5007e0d6c196422d96be27a44f58b750d8215b2112cd790b9a08a402e8177870a17543888e071c321344200409193ee23344d9860b092100c63e0817700620f0c1dd83bf078e0f2c4f689f5044a137c04889ef0f8e1f244f884890bce1dbc4f54091843227bc19f822d0cea0242116c9ed0432029c4fa89e9016a21f41488339067e19d44f8822d08ba22e44a787c90f8e1d6c244882713d508b64f6821913ea0d5c4f481c5008e01f418c8155088a18cc1468a010a9212ec11e822c844b27dc466851f13e1024610781bc80fb27b402b849509860284358863302a6062403e80910651086643489f4837b084425080a1031105de01889f309ea05da018c03102ef1e244f8403180621f02050c2c9057500c64f7826f13d205dc1488031041a27c4050845d1172253c3e3824b104e27aa050c9f10422083c10689f505ce28841b883e713da17c443a818900020b2415d849d055e015c14e8767049620cc2228282806327c413788b913d20a44018845d129e1f243e3875b0912209c4f5403186e209bc4f7866b0b0611c423189ed049205dc4f7826f0cd610240de844508c611c46f389ed10ea27d42f88e4f05ce31dc510837107ce0a445fe80a117d21bac14385910e1e2d7c330871d0d4631142ca82a51a1216844fa850f1a3a16d44f681ed099a0fdc62087d3190a0b642398d291a7e19dc2e287c90f8e11142f882e707ce37ec6b68e21098626f46258c55043218cc0a98315069e0d5439f80310b8e18dc2b68b748143121405084bb0346086402b863305920ce40a9822503120cc404883bd06510a0e05081a284930a0c14582488b07130c25d8484849327d417382488a6f015c18c431585a20b2429b858284330f3c10c831491030a2c10c487593ea0b9c0158039052f0ef40e241bd93de09bc4f481770f8227d44f887c70f920b9c4f689eb1172082c13c8a2108e20dc41f38291091219ac413843b04961e2c337894f02ae237c22e8633037a246448b8445039e26f41688271052e0d3c1de886c90e30fa4437c6550ffd09be0bb89ed13e609e4105826f07ea02e41e483bd13de09d40e787c113da09e41b883e713ea1d0c0aa815305c20b2415d886910db0c6402b848709860dac35848698662286c197477192b61b641e889af12311d262618056897f12fc269417791720a444f687d110d21f1c3e487c1129e27bc0bf81ed17fa27c463b89e9091214fc16d874902ee1d2c3b8866b1c9e19845f484cd07ee1c743518c41186e13f468e89f50a1e342437582870b221c3c6228595054a16842da87d3190a0b642398d291a7e19dc2e28dfb1ada3884204895509de171c6f38637189615aa31bcd6d18da32041f486550ffe359c4368d791b1e11e418985cf8baa1c4431b85ce90db35b46c58d751ab23582434c9ed13e605fc4f748678cde094a335c8b910cd04e609981388ca3194433582aa8f0b1e140c446d3933a1b4a433c9970df121961b883d501860f322bbc28f07ba086215bc20d04160b6a153c2a7056e15dc42ac50f1a0d213625d84b4909315cc2bb46a593e6082c35248478d9e1b440d0484393ea0f540e24561872e1582296c9ab0a59162e105858b13e121062a6883f8c3e09aa2fbc6e30bed20f613983ce90770a54139826c9073119c135482d8dc220b241bc46b13dd20d60ea843a906709e4229483182ae12a208dc11b068520be10686e307ea09e44f946559a3a27d4684850f0ca920b62e08766845b) (q (ReplayFast.packedGroup 6 0x105211cc7f70471150e45f854287a7116c1e94243848627a221bc45d086d15462a889ea8c0b1b7c45f866f0c0905660ab81588563017c15842b385a20aca333c21100fe08aa2dccb8b171216e432141779af205da2e0c9bb0cde199a2c8c40b0a7a0f4201ec03d0f8114fe14682810a7d00f645c803c89a71dbc08b43e993da05f42c642bb91221d620c0c18102fa062205cc6dd09a500f64f689f50b22010415d83d5017200f422e82e7043200ac4fa829106ba253c430875b13e21f243e384890b8202bc4f5876f022e17d41f4866d0f650aee2c889f113ea27b402089eb005600f43e387c909121dbc2e1889d10d621fc05c82bb08ba092c05787191042207c47781170be916464f889e9007a00ac14886a50b22253a352c9e9105a1d6a2d5c7570e8e0f420bbc05d1b1e05da2c8c7c90f8e20b4244843b0f1619bc46f87b28a0f1b343a0448d98d6132a1f4c33b0bea141c0d5404380860fa215cc5ab13d1024643c889d10d500f63e0803d13e2024201ec03d13da27cc4f7817f09ea1a9445c82b8852f0f2414b42bb8d0e1f2c0e242b993d200f44f984f513da27bc0bf802b052227c413689eb06da2274149c9eb0b8626ec2db8527022e17d43d9891b0cda1e84233403d93e20a4c45c803c8527233415d403d98960a4c351871d0a4200d46208c55005627ac44e8be90dd60a1c3878c451c9e31e4285848d1bce102461b89f50a1e27b46cb8d091bf62fa437582870b2238844358d1d10fe1f2c01e821906aa20746ac82b8891b27c411c85c3113a26ec148886b087619bc36787b3091a1e1c48f87770eda0d0238ec02b13d21e0c4f5426d93e609e4105826c8b9f37ec6f384090b9d1b461fb84fc880b0e94202468788ba22e421b42e585ca0282283c7a10f32141a320c6770c820e12335c2930d45195638e86a28c8b34f43ff456989ea15a231ccd1109bd14de16785368c130c6410c43af87461a1c1f983ae834b2e2c5c481a50c8517b64fa804107ba116c05c41b582ae06d22f5c50d189916e6002862a8b6706fc0ab88e6835f2d7c4f48be913da27ac5ba86c1035d167e3b787368ad30f9c17388648a871b3c433452b9a1227d468e850f1091046e08d854889ff130c1c144f993de2ff40f68476806b2fa44f689ef17fa07b401a44df9a4a072a25cc76301860b6a252c4730b710ea66c08d8307520ec4500424993e6082c207840d0491127601d81be8933321416c449593da07fc2f6882a88eb179419144459c1e249c7084433876615a21e9c4df07a622021dfc88904960eee244876f05b50cd64fa804110850c9e125847d129d06562638189063a065216acc190d4502e605c81c4805700ac23789ee859727dc460852a855312ec25c4261877e134a124c2e107e908e62cf86d0846b17d441841d3863a0b2c0c441cb9a761ffa015c02b0f1227c20d2c1db0c5502e619a8326815f16cc2b240a7855217d201ac4cd07ed00ae01587c08063014c033839c80571f2c4f680350fa200ac4fa88b9006201041448291129e11742bb832d067a27bc23881d3147605f40c081b5063a05540d2831909861ee432286b0806b1f2c01889f5017227bc510847113da22e40208289052200d4222845d08b6253c3e387c90eb6029c1b883d507ce218410c89eb07760ce41ab82e313e206fc244876f0b7a055c2f9811700f9029e05c8291006200ac4f689f5117237ec4f78471006a111422e894f05261a8c3ad81c705121f1c3e48463144201046cb888f0776029c4fa89ed08b6379c14481e7035a177c28180810976090411a820b18ee222a053c1bf02aa054c18e818901420b241a78311063221b4040805713e208e4099849d090e122407a8101000e08bc3a5854280fb17d4254403593ea143c68e8d09006227b405c89ef144200d463b8be90dd60a1c2c8870f0a421c743518c450b2a0a942d085b50bd6365c0f68bfd099a0fdc62087d3190a0b642398d291a7e19dc2e2807c805727d428789ed117200c40208d091a3a02e41448dfb1ada2fa437582870e1e16441488e21016a00ac3e88261129e31dc3e5845d0492210c0e2832d1b2e0f74053833d09f2356427f843308ea28ec0be81811bce06d418e8293081205540d286a30e7e1264727849513e100ae3e581cb037a00c405a89ef0396111422e802b144202d44f689f500820a241b883d507ce137c10c83bb06720d5c17181bf02aa054c18c833f05a900ae05c829113da27d445c894f05261a8c0e5803113de00ac63b8de7144202d402082891bf6365c3ad81c7111e0b542c68153015e222a24acc4b0c7106f610784a5037911164f689f5008216340dc81c5065a0c741ee83db06720d5419e82e2867f02f403d42e38bbe1d243b541cb93ea143c68e8d09006202e44f688b913de00ac63b8be90dd60a1c2c8870f05d6148438e86a3188a165415285a10b6a28842f58d9703da2ff426683f718821f4c64282d908e634a469f86770b8a01f64f88315067e19aa015c9ed13ea0104144820b09c2098c0e5845d088a1634015831d0f9627b401580b513ea0cb419c833d00fa0c620e5c4f509c2082c2318a21016a27b44fa804105120a444a7875b0f96071c44783bb006a0b540a984a10396079c2ef86090a0602042458241046900ae4fa82eb00550b561dd89ed03120c7405082c9092a0d3c02b85df0632) (ReplayFast.packedGroup 6 0x112c45c87c70f9210ec24485bd015e158c3a083e5076e1d1408e86bf047e0d5416186fc90631c8421d482190ba08f611e8605043a1f2211ec23d0ede0da42b4872109d61b7c21d423d90d622e43e387c9047903061f383710181114626e84508f4f195c45f88e6846f0d541ad82368e431dbc39044578dc21a4a08ec4570f4e04743a983d086d327d43e043658ed6078211dcc6118c6091440e823b06ca0da22f4c20b0bd11c8637084ea8cb7196c49284a88c5f0a54317423d93d61dbc30281a1091216f4349881f0e4108de11e8236901f0b0c1a84807901a203c37d43b78bea23b43e683b68c6f27a43a8883886971d443a041f3832e13dc22541f183e6068a09dc055069504d609a813b034505ee0f8817a83df07c40f78a00883f1de431b8d8a86cf27dc3f6841e84830d9c4fb40c181820f541e6423d848208f40d147f38872112a28dc20f0a350a7e14f86a105a9102e306840b0b4a176a03cc21100f11dc63a886890e821b7c21d41cf8b860cec3d089bb1089027e04e809f0699067e22882e90e36067c0e786b08eb313145004735827601ba392c05f0e351c862f98525022e20842fa86fa814f247c49080a68e2f13143ec46ff80be148a32ec28d0ea203da2fec9a90bf917a610685e909d517b604e809f0869174661f8735051515de22a84da88a311442bb429f894e0a7c351454f8cae239a2a2c1970ba1147644b84e28a1301541ad871a884727a43a886010d9e17d2169c3e7079902d62118dfa80572fa43758287001627b414889f1189627bc0f682d3005602d428e854f186e310c62c85950bda365c3fa87e90fee27dc7278d6d08d611bc2318e210a8a37ec3e087c90eb61b7c1fc8d1d13ea34243c5894f0a1e2ff460282d50c8e0ed42da8de70812237c41889b90a120cc401a86608a130b642398d290cba256c4aa828b18ee138433080350ad61424265465d9a7e34442e287168a1317dc10185088bdb1474431456198d60b622a7c51d0fee0b4c0a4824b0e4227c20bbc80d1b0635642e3870f02ed15163fb843a89ff12ec27f453f923629e448b451d8ac200ae01587e9007906d62398758805720dc0da829105a600ac22e88b90fee1d6c4a7433d820a197428e43398e4a152a171c9e90a9e187c2a241b593de06d44f889e9100e00f43fc883705220b4c3fa87f30fee092c237846308e222e43e4843b129e1224337878b02ae237c48c89b9137a27ac24488b913da1dbc1dd87410bce082c3a38633090a160c3b884bd0dfd06d641b89ef117211c4403803d0ff20a4416989f113da1fa43f987f7049614644fa85ed0f961f2421d804109ce12243c5853f067a0d5c19c835505c606d21f2c3e513e115be2b78d10894b0b6425248418ed606e22e8c43d0ba120c645f866f1231201e4fb87f5059627c2390c54308751af669f85c48d1735642bd422d96be27a44f58b75045a1b042d7c5550a1a19da169c2d313ea1f02220c6770ada20c2169c2d30882388463c89f313da27bc0f68be90dd60a1c005803d0fd21fd46b689f71c9e2ff427a8521180a365c01a82d518820cc46228c5b0e420a2c16c85950b320c046f38d1d08de143c6948dfb0b5e34fc20485c50f82089468486bc85a7210401e886313de11bc6cb803d0fea1fa44f789ed1bce31e40f68be9100e129c16a89f118961bac1438c4518b2191c24c803506620a2c2cc8e4f1ada20dc710800b0b2a0c046fd84090a1e16bc1698d111a121f02169c7af1a56171434582d2908327d43e048318a1a1552404c1e50e85201e10d8b748223052408845138a2627a2380c9ed05121c0217bc2f701411c5e26f82248d7b344426fcd1d0a1e137a103c2070d790bce38b800310390a6617982988faf104c20887d68fff16f429145eb899617ac02147d793e60b84019466598962d7c33084cd07ee15ac4f489f10996199402147b99b160c4a3d9cd61045235d423c85cf10120c4a332c66504fd1eb62cc8d288f0f3634189478588721e1238ec23f04651bce4cb871c8dcb1b9411545fd834217f432c88e68d9b11ec4cb874c807b20dc01e451d8d9a1474379430588f6265c25742dd85ba0c12320c4730b8e34a402e8d3f0c82173a06ec4c701ba0c8a149c9eb113a0a4a39cc739051518ae5c5862b1711108e211841d09591db652e84ae8ec7086c26647599a521d2669f870e8e6f0dc439b46398c7235821b5c4bd07ba0daa334c04107aa03da260c4c11099194e46286df0ca619a4155473f8d9a1eb239bc4c7095900f601e846f13dd09b60bf826c8ac311042b046db8afa1b6a38ec8bb0df1089638c82248dab35ec6c74677986e312c05c4651913a21aa088c111091108de3dc82370d6105c6084810302e117de6308c63048a1f5a2b0c03d08de27ba109ce0f124e3842026c60b0099039621e89eb0f0627a206fc20d01bd033607280cd0ac1053e1098013029d16863a885f68b37234436a8650833f0044007819e8603166c18042a5854a0c021dac59b0b410bce1da82f285bb0ed416e45c58cee171238cc6771acd1c3e33b8d64856b0ad43874287850e1c3a16ccc8705b11a8e60d86a28e0726f44f846dd900e27a2340c89d0d010eee1dd89f2856f1a2415b45d38ba627da2cfc59f13e5160e2c189f68d9f21044f446338c6627b2352c70313d50b5e08482d681ab03544fb441591a6))) (q (ReplayFast.packedGroup 6 0x16fc4f8876f13761b84098467597fa27bc4f48b5f0d821f9a232c40708c90806148871a8077068c2ef803b04010dee46d843a868727b422a81e503710bd61a189ec831f063c17a8674806f02fc01b837a83c727bc0f08a2103c50ee63e387c907720fe44a7472b8f82347468487be8e4327ac2e1889d0ede149a389c64d101607c21c5c38b0f911c2e27487168a9726a43898851125a152a380c9ed03061c02232c45505d21192372c8f91bf51ab635681a28dbb04741b589ec8d3f108415043d993620f64541852e8d3b27dc3b684848d07098c21e848500021c0c110824a8b771c0c2638362866709e42dd42438666090c33ec04713e919a626187588c4f27a443e859d0ac518863ce81c48213042c084862b13d5154e2a989f0856b0ad460782870dd62fa45f38a43182117ae3a588228acb1594021412f825e1b92060c2e70181118623089e885ff0bfc2f5437b80220dea1a2c0db0689181e17f8858867b043419e40dd81ba27da2bbc72113e513fe27f89f686d70ba42bb428f851e0daa260c4c113ed178639b89f68b23297c3eb458d8ede1cfa0b8c10b02e1039617080e4842b26344fb407b86f2085405d807a85f30ddc17c453587e619a2215c42b13e50bf617e8534833f1d940cf45498fde20b20a7c00f029d12be4258d8087b30f644fb43bf803a00640f843978046007c0f8434380821632187c76f13e10c16303867d0c4d0b2e1a1828d0db900be1a8802f068d02860508863059627c2050c0a113e627a443187c90f8e27c41df89ea819b17844f640a1823e27a44f683c510c60f2c1e087cb019e1f043e487c713ea03344f8859d0876075417083d30a920284045830f041612b427f84c5030e27ba066c3c510b6218c1e580cd08760754170830506dd0c3e1cb8682830f27b40bf834f06ae0c341878840819b27ac06685bd13e103361e58863030e27c4292820d13d6033439b418793d227ac1e5885b10c2218c29280cf023e27b43e583c50f8227d42c88621030e1a7430e861f05c212bc10683c1117217d434f8291125e23b44f781570a76096448a8867039221d234fc9e913d60f2c42d886110c61494067811f13da0f142c88621030e1a7430f861d0bea22e4170891904b2206234ec20d0686149c146872b0e151886182836e895f083423d897f095d0c163ce882504160c122c8c20d0e06260425642f78f8a27da08fc7c90f8e27c42c880c313d2218c42d82f7023e27ac2ed861f0c3a27c41e283cb1172257c2a483b68b2327cc34485908a930c1410582ca823f1f1c3e48621018627ac42d82f7023e257c4f485490bb518864f986890b2227c22a4c61f0c3a198a29bc975140505d629b82cf06a1047e46982f710b6218c4fb811f13e6030c06880cf087227ac4af89e90bb6187c30e85f50a92257c310861f0c4618744bb8975084e0edc0ba869c8a93253c2a484a88d3b268c50145498d3a1a7c2a4411f8f8e1f24344811f0b2227c22fcc291129d047e4fb88d305ee216c43180c313d2176c4f5861d0c3e17d44af811f0e6217e4292843b0cae12a208fc7cb0782097c12b88d301a2033c21c868912be253c148888101860bdc42d89eb13d2176c30e861f0bea21841a586ff023e10ec469812f095122061a382a1012a01b4170440b881627a217bc2f713e61f243e386890b2227c23d2c319069d1cf608b81aa8b2327cc21584890ea212e44f4454f83c200b439e42f7818627a417b82e103aa167421d434f869e28841a842f7818627a42ce83c510c60f2c17b83c101a2033c06189e90b3a02544f5800110c2216c3e587c1077210ec4fa865712be234c4f485a509521e942fa86cf0eca1d742a78439129e0a444bb835106ba16422a7c0d513e10bde3e483f90b1627a42ce895f060a153c3ce82f690f3257c1db424f8f9615dc12742c1857a0b02294c28d0ea214a231ecde70c79212e4258d828c7b37bc31e4843830627b2411c7511046210a31ecdfb081218f21b9c05506e500b60f0802d054121b64af895d13da01044fa486785a20d1a432c3f3086a28841a7467d93d2220c33e48598bd60a2a426cd8d0ef11b960ab812d0dc9210e2f881a2907313cc4f9823f13e10d2652783488a9f1f2421d847d0a9d02861be80a085f3104417c404f80c2013c1cf483780ca01441cf437b83220dea1b2c9ef02fe0d9214fc4d513de2ff4602829e906330fc4f88c5b0c8d1f6e4f485a910fa0d0a0ccc1990fb520861f3880f859e015a2f5c66109aa301416a83308acb11dc2f540b9989a02e2091c1230ac907de1a48a55069d07c66078c1113de07dc0f847c58dc614ba240c9f7100212021fbc20d0d85010e33084d5180a0b5426683f7066230dc62580428ee3183c2dc411d823a1f2a379c5f706be08ea1a2c3450f1519a616883468a0f1dbc283465b8f321f122f4c05b0311158e23385da823b04744f889f70fea0b2a1b7c36f05ed15164f482890cd10da61aa880e8577257c45c865a823b27ac4f8811d0ede27a43a886890e821b843b8423f8fea1bca11ec3eb0b8d067e4b682ba823b27c44f5876f023a13cc39084eb0dbe10ea08ec5e906d211ac11e811d0822104c302885d0de608fc2a282950536067c02d8439038e10ea11fc721087504761b485770bd208f443086050d9a11ac4af86890a12225c44f876f10422164418819704f6) (q (ReplayFast.packedGroup 6 0x9443e089f51a1200b4039850f076a16d42878e4f1ada20ac0ee407384b201c403989f104421d0c302843a83bb365c6f38d5907d6171c02e85cf070a363c6bc870f1a7e34a4239833105b106de2d58740822b1fe424b406b853a1a944f84061823216ec4fb80a704be095c06880cf018617944f4811505220f9c030806b04b201b4356807708ce220402f842c80d701842dd89f7022a095c0538119019e03442f280c313d2097c320842d08ce1f5c4f84061861e095c08a825f04b6048c05388d30b7627dc08c80cf01a217940618923122a09644f78641021604341b881b703ba11ec08384b113ea00141288523053a0e74157806b0cb601820dbc1150522095c2dd89f712ee096c05388d30232033c06885e5018627a412f8251090e27c43eb81b7000a248c48a82590e7a154428886230f3209ac0ab87090952267c36c426b8a9e152c36c8706836f1dbc14880c313d2097c12b846708d208240368640822b030c4f48119014e234c06785bb13ee03442f2891b124a248c233836304b2095c21c825f085a017c150811513e219bc2de843a822b030c4f489251246119c21688d30a4e1ccc3938393086e1f2c0db826b0b4a04542fa42b98bea14fa14bc2e30be904662dd89f7024604641b88703014e0f044f88297053a16f41cc809505c2075421d42978ede030c4f485b707820f2406885bb13ee029c06785e511a6097c12b8523022e017c2fa853f05222202030c9ed0e86177c03380610466011e4f4874b060a21f415c85a90fb6168c08d80470bea04c4383879d08ba0a5a224cd110f5e34ac2d385c51c42102426f8224823304644f8414392be108c1ec4119828616ec4fb80a711a626bc4dc8503080e1dbc4f485b7127a1f1c3e489470a7e12243a08925123e248c2d585f50eae19ec234887702320454224886b102214f2281ca79028627a43e089f5031616ec05388d3024635b413187c70f9234742bf84890a1e123c3e387c9137226bc12f82571212125c3fb832712b6255433d85c0891f1354143800b0caa31142ca8e2113d21f0468489f51b2e393c6f38507092e30dc10e8831055635641da81570b6a0fac4f780350f4a1db4198882b08c1050e2dd89f7014e234c131825f04b6095c12880bf0176012421c89f114f2140c4dc89af0ede1c0c4fb829112ea1f640a188d3137225d447987c113de26bc3b789f708f6123c3e5893b125e1f1c3e488ef11da12243ce81570e82160c25e81eb0c0a1d1410e84e2828712143fc831d12761f1c3e4886b00da12241a086410e82050c28845038a7e1f1c3e48489024210ec19388df0555048649189250ede16f408b81ab02421fdc34941eb93ea27b43a181eb03ce140a300c239048610ea1c9c95f0725170620e84210542017c216420984be095c06783e704121d9428845bb847e27c2016c9ef005a1cb4284445787de2802216c9eb061e10b2212c1d7084a0c64392412993da04a417a43ed8ff221f443540a7814e27ba0a0c0c30141029e053823f13e1029e1f687c9028227b42dd814104c61f044fa86dd13da1a244af87c90f8e096c3a6847b04be094443e8a9313d202fc02489eb1172253c22b88f7014d115e54988ed11de195c40f81a108ae27c22ddc86b043a22e44f886df0cae094e3d482aa8283098c3e089f502460fb43e487c70f9634240c58d971ada379c12f825b04ae09440a086dd1c4235644fb874d097a12ec26a828700161fe43fb821d095a22e44f88c4b0eb6194c3d484c5098e1b7c12981270b7637ec14f80350f1630dc3d2829108123114198856b02ae20c437a85090b2a0b643a183b50ed60cec1f183690d650506435887d13d202fc02489eb13e2029c244876f04b229e433781a1015e16f408b85230bea1cf2053c9f1117227ac439887b0e9a11ec0a086e113d617cc43e89e910f627c4110876f0b7a1a4c4dc8527103e029c3f74141917227dc21d875b03aa0c744f884ad0dbe1dbc38185bb0e82156c48a897702820f42258c8b90bea06ac3cb87ba87db030c05043b793d222e43a8895f0d9a1b3c30083b687b3195c4764123824627c20e2c86d08ba07144fa43d787b227da19dcd1d0b3234a42d386a907d61c3c6bc85cd00ba17546c783850e22381c70c84d107da0b741eb84b11c2a380c6f787791b1618d46ba41318e121bec477845d019904a622e8455129d048e3f487e5026227ac390876f0b86227408b833b137621143d0812903561704091843a8fdf23bc47481570de104a64f585c30ede04a239ec6411172246a094c721113a04a439e47e58dbe1b8421d47d78cda1ab649288b9122904c64f589f10ca604c421d41c58fca07122a7c73b0a9e08c21a6c31908de04ec35642c586320b141a647c580da0a822bfc76f0afd1e96011801f13da05542ef84a0877b0ef410c476d894207a44f6472d80da01da28cc72d0a311d66148802c8c1327d40aa8608811301c411980750112078a0e2c45d10da0712320c05f05220a8231acd110eb1118616c864084871a3c2a141b78186097c128824308c206dc04986348e0f26a43e6870709511d9602f88808eb3137c6b0473f83da010a39bc5bd04951ace40e84ca8b7f0b9c3d2434b8d120d2a03bc09700520622038c07700e2078a230c24308c10dce4f781e906e50b2e35982cb13e9141e4f4874b0a0e08e4347843a8263) (ReplayFast.packedGroup 6 0x27ac0ad842302b201841688120805b27dc243847b117238840358dfb1c9e10245fe82b5001627bc0918d6d1bce098c12f825b04ae094428f89f51a1204440528015012e024c016847b1172147c4fb848700c20b44036812112be0f62036c47b1172147c06189f7090e393c0358dfb02220294000806105a20464090402d9b2e02540c5868f02860a7c2c184bd186e311401688310b2a1f644f58b75076a01b430289f080db1e9401a882b06620b644f8833b0dbe1e2c06c815703d5011e242870313e205ac62589f11ab222e412f825b04ae094406780c313d62dd43308675053e0cc40b3804712ba147c25489a902ae08c439d822b010e02340b4806d13e2194c33682210f7901b60b280050a9e01b403a8162808f030c4f5876f117227bc03082d10246096c12889f5029a076c1f382e70b7e0d1c37f829d07421a644d48046829b2ff415a80c30cc20a7c62289eb16ea19d462087d305b2342423989f500161654180876f019e388403082d1024635b46f3826304be095c0b281070f3e05342018d1d005a34cc1f382e71a5216d41a38d3f07d61bfc38785c70b7a35e41258d8f08f2173c1898d8b1aea16346b08c3709be10042b7416b9b2e02540c582430c0a1ea436f829f0f8230dc4f68be9006a0aac62289f51a1220c40f683730662055c09785950e860e9c1da882b05b21cec07385df067600145ba866482cb27ac3b7825f04ae119c0b2416793d61dbc030825f04ae05bc492846702cb11a4104805f0f89056e45c888d0a32180c14b415980c223d447f88b9012a1a3c4a788df05561b7c4f84143848627c2090c9ef13ea048c3d280ac823327ac45c87510df60aec32d86cf0c6e119c0d585470b4a1a5c0d088130b6214943988526822327dc243847b1172097c12b81d500da0a8402f809513d610b4088861d0c3e21e2088c9ef13da095c12f81e103ca11ec45c851f13ea01841688123015b0f0402b85be814b22e428f8d0913ea38842048bfd056a002c4f781231ada379c131843d05c22d7c4f58b751b2e19843608675053e34746208095092e311428787d302861f2c2ca83b506621e9428485b505b220ac1f58473014e34a469f817680d727dc03082d10246098c12f825b04ae243448184c700d627dc203811080d70444035840f081a1074210805f004e0c740c489f113d61a74025876f075e0294056839313da1f6425e8364822327dc2f084c7095a21f43fc886a81d71df41a540d993d21b045af850700e501de4fa80c3017e02ec21c89f704be27b417a843d00ee024c309887f0fea21aa058c7f71111029e10d84d5050e0a7c6228c410fa6002c2ca83b51bce23a437d865900e60cc4252407397fa27bc4f68be90e7d01ae20e869e80c327ac4f880a702320184491807304ae097c05385bb13ee0464030806b0ede248c4698a5d122a246c12c866f0c82148c2de843a80d71dbc49188d301621dbc4fb826304be096c12b82910c820a8429180270b7a01ac469848508f624bc3e640b19236247420e866f0542017c29185bd0875025643e87c9043a21aa039c8d304b2108448a406b906a0c72030c06113e2095c12f806b023201cc320876f0a4616f421680a711a602542338653087502564f48049122a19bc21d4073814e234c12f82571236247402489e90b8227c4336846680c316ec08c806100d601cc04a804906c627c4337843b0dc2048204ac061014e16ec035807313ee249404a87c11a12062c26a828700160a7c622859511a60e4c01a8c410fa60ed45f489ed13ea18ac6cb81231ada379c131825f04b6095c4f48467022a2d7c4f489ef03da2ff47278b7506620b64239842d00be0a8405a844900861d2c3ed409584be095c21f841308220a8421e805f13d2119c28889f080e7062c26a82870016048c131825f04ae0a7c6228595127a1f044fa850f1a120a44150805f16ea34745fe89ef03c223e43ac89250c563884216846716c21f9c62087d3076a16d403981e513e227b43b786050fbe1bfa039c50f1c9e35b441581dc80d7018408c85bb13ee029c12f825704a2096421083630d5a18ac0358487093627c43b787c113ea01cc148842100da097c12b8015017627a4234805f03b224f40b1841502da1062039c07304ae097c09187c113ea0a44016806d00ee347428789f103160a7c26a8287188a312c62c86470016165468483b50b6a27dc3858bfd13de108412c8e4f1ada098c12d8163105605940ad8095017e10f4341843916ea024c71080b113ea098c12d825101ce03a4075858d03520cbc1158237051e0562058cb610fce077204ac167082e05ac06c80d3002224f420a406b8232029c210825906c616ec5fe89ef0d5a18ac030826b0232029c21082590d5a119c157812300c204543e089f50232029c21082590d5a119c1b189770522234c48a825f04ae017c0ec87cb0e360d7404a8337063215742af803100d602c44f883b30ede1a942de849710fa1d6c088853d036d025609180a700c201b408c842104b20d8c2dd825f0522095c02f87cb03b21ab446989150316098c1a38095087a1f044fa850f1a3a27bc1488d6d06d214240d181d70356159c4f88497084624f4088848e855f14444f8426b93d22d845ba87e703161354143829f188a31043e980bb13ee02fc21c8e210246002c2ca8d1d05221084131825f04ae))))) (q (q (q (ReplayFast.packedGroup 6 0x16d41f585c700ba173c1c28d8f1af21c3c69f872b062a0b6201fc6ab17cd00be4f789eb04c602243e089f51a12095c091802f1c9e009c12f8251007e388404c80c31b2e062c32a8d1d1ab200d4038850f17d21bac143800b188a165462087d3076a16d41f588d31bce35b402385c700ba173c1c28d8f1af21c3c69f8d2908e60c5416c407193da01c44044099807e388404487c113ea143c4f8802f1c9e234c0138d591a122fa4375828700162d7c3308655188a165401a8c410fa60ed44f486c113ea379c0918d6d04be09441318d1d0b6a0fac28387a5008e0cc42e382d908e634a469f870f1af2363c23c85cf0626362c6ba8b751ac201cc43740479b02360c325882b0dee000c023403f93e202243e089f50a1e34245f486eb050e002c0178e4f13ee009c2048dfb1bce048c6b682510822104c01f843d05c227a45af8b75035e365c68e86c10cc219546228c410b2a1f4c1da85b50a0e0cc43d282d9105611cc6948d3f0b8a171c02e85d51ab21c3c6bc8d8f070a1c44703863d0ef2362c6ba8d6100e621ba044c08913ea1f02044c7cb023a00b41f989f112be1a24287860511a638843e0894f0f9221743e3843b052214241b489eb03161354143800b053e31142ca89f109122ff4684802f0132365c0138d1d1c9e10246fd8de7024635b412f825b04a2095c2fd857f0d2630dc4f48b61010a20744188089076a2dd432185b50fce0cc416c84731a5234fc2e2822510de132c625856a813300b4430407588e21c5a025c7470eae280a017c23f13e1009e013846f13dd009e025826304b6009c014804913d20b3c01683f304be095c04c83c9078a00bc1a889eb00ea1a0204cc0270022005402480a90132026c06940998246009c00b8011002a0b3c01683f306ee065402b809881531e244f8404b8d8a131c3f54029802e00444fb840d0645009e0918049059e00b41f9825f04b6095c13189ef08de009c11f89f0804f27dc263804b004e003c0b0840f029e078c214874d0bc201c449380ab0152034c3e580d706a20c5c0518430804f0fcc0c48029004d050e207851a824308e421d41198b4e347469440a596ea086c32a80350149044633084cc81cf1d2c2d489a90679036610e803c815b301416a40a793d61ffc0d040a5841631dc19440618042008c030409793d2119c2f7408d93ea1f02043cc5918dd01de43588030875019e4ae81c480a7014c033839e804f009c1a34075896627b42d089f080db10e41b5402d805a08fc4f8406b8d921c4a01fc9ed03d200fc23f406187ce16fa016cbfd056a002c0168b610cc20a7c6228595024627a40248dfb16ea27ac0618d97017602fc727840913de01846b68de704c6094468e806b1c421f044fa8d090a1e27c46258c590c8e0ed42da806d13da2fa401a81ed00820cc416c84731a5234fc2e2822509be34443d280750486194c2dc807280eb27ac4f8876f028a1f2421d84890b7a22e45ba89eb17fa27bc1f281170a4604942fa82b10aea0a8c159810d029616e409886ef008501b64f888b9072618144858907044210ea035c9f713de10e436e89f50f8100b64fb8123005a01d43ce82f900da27bc2358d1d13d61b045ba8bfd056a002c0c5829f188a16540358dfb1c9e10246b68de704c6097c12b811d0f3627b401a89f51a120dcc22a8c4105d2143c36e87a500ee1f4c209882b16be0ed417085b51b2e025419882d91ab211cc1f58d290b8e34fc02e870f0baa35e46c783850e22381c31e87791b1635d46b084df1a2201cc2cd851280eb27bc016846b1a3a27ac3608b7517fa0ad4005818b053e31142ca806b1bf6393c4fb840900c2048c6b68de704c601d42098411087a0b845af86751b2e31043e9808705d2143c284887d023a21ac3d280950f82051c3fb882b01b6342449a8331076a0b642da84731a5234fc2e285c700ba17546ac870f1af2363c1c287111c0e18f43bc8d8b1aea358426f8d110bfa01ca043c7c113e901d608e89ed049d01b6016806104be096c12b82510296248c00289ef08d622e43e089f505d214240368075126a23ac0ab8a770a9e08c439d853080eb22e449188ef126901b623d88ef126900b64fb802d06e20fb2016c06d005a1f02036c9f50f81011e4f6864b075a1fec2ef803f0e8614e40ab8886805b00b414888b9008e257c344894e808f27bc128825f04c6048c6b68e4f00d637ec0168d5916ea27ac3608d09008e00ac4fb806105a2096c2c189ed07a61e9409183c9078202b42628186808f27c410d82911172388420489ef1b2e025406d80e301fa181433786530dbe0c9c3d2803500561bd4155879d02ae238446f86f116be029a016c06b1c9e098c12d802d095a1c0c6ac8c4b13e238846fd8bfd056a002c4f7806105a2048c6b68de704c6096c4f58b750d821dbc10d829f1a3a31142ca8c590c8e1f044fa8d090a1e0ed42da83eb008e27c445c89ef04b6094405f80c30176039c04a81d5048619bc36f82ab03120df42ad81570582142438e404796be19d419882d908e634a469f870f1af2173402383e7076e0b9c1a3802f13da2fa41b4805f03da15b435985111a22187c26f87b2808f2d7c28386c11b2e0254224860500e500b645c8e2100d637ec727840917fa0ad400589ef024635b46f3826304be096c12b82511ab2011c4fb8061090e00b447a81590186) (q (ReplayFast.packedGroup 6 0x26a46f388d308422fa45ba81b703d607b44f58c79086227c40438409001206bc7108239108e126421d87bf03aa19bc32c854317fa1af413389330ec6103447688711bf6248448f8739059622743f489bb0b86138c386855888631044209826685cb0e844f980b30f9610c43e088b9135227d400684e109d229244f6817f13d627c411c81af0876075432c8543063a24cc473879d05ca10f413b84ff086727d402086b1056a086422c878e88630e8405989ed13e627c40bf89eb0f8227d411c87c70f9210ec42381d5001a0c7413382e50f3a26a423e865911ce24cc3c6426784ce27ca1fdc7cf1c420fea217c36d0dfd099e21e8266816727c44f58239016510b644e8772839f22743f481ce884711c421143f98e5e0fe2213c5bd022d00263bb889f0011108e14d87d881231fa40484421830e2dd220bc41703b1107671084d0816702cc21d440f9c3213621fcc4d907f10c4e4348313052d0fe61d7840e836321ec3b081b085971eb468882cb1a4a01740e585d504520fe220cc12113e1105e35080ac882b0bfc14c440f85fe0b72081cd75020615c2123c1b70d42091a1fdc3b31c320fec16e43f987660e141fc82dc87f7134417f43f98e520bfa1eccdef07b10c0e6c5830287db1c442eb43d98e2238221e4cd7b1b210f166bc85ca876f35e46c8400b801616521d9ce4f0bb90ebe727858885ff393c2c341e587f20bfa034c06913ed00ee01d89ec832b07741fd4151841e054201bc1dd03c90036006803681c7038c0ca41dd83b2077216ac6e50951091e12382d487570fac2e443a78ede13aa1d2c9470b3d0b6e16d8554870719343648382845335b41144243859e37ea114c229048635e2165cd6d0b9635e46ac82d884870b2c12143a193d627c4300439f9b02360c1c78103086501be18c806f034501861618060814f1dbc053439d8fe216ca050cc63014231821cdc0230042043a081c103020a0bc2085c10b021a0bc21c7c0190036043a1c1c79503e10dce3ce80d886930fcc1a4858e86cb0e5c2dc425784ae21a206bc18301ad0bae4f68be70c9a0baa034c069029d0d8e16882b886bb05346b0429f980a0a7a1a2c8b910f10cf60e5824286771eb412842d99a220b6219bc8710da10b6611082d8836b143c0da4331864a112a196cc79004e31da143c8bb050d0ca63fa898e84a31d243538250862f30dc15143158a1635b46ba4313861207c2037c1e900aa01ba187c087186e20c2182c39b14ae0e8217fc1a104961e2a17dcd1309ad00264bb800885f327b40c184550be1035e22a80d685eb131c40742f1885e143c4fa42eb8ec621a216dc06b10d10b6612882cb9a3a349215fc03703110ad64fa86b1065907de16181f683e70bec23581f285670d5c1f1835085630da40d142af843a109a156c5570cf907660ec86a317fa0442155c5df0e6a068a154c55503e221a2151c6d104b207fa150c9eb16ea1b04267429f85aa1a840db429790d21a840f1428b852211ac4a74287932e1fd437c426b8bbe0e941d5876a84c7141437f425f8932026212dc11110d109666258868836f06dc3518bfd0ec5095e5f4876282b30774438815917cd00be2c9802e848f061c12342519a821c3a121cd410e3108c66a085c4844b34fc38c41198b320462110c5991a55086e2398118841331b416c41ff98da0a2a0fec2b5188507ee1438c4283d70a1c622400b850e002a0f2c6b509f9078e35a856a83bb1ad462041d98cc2129a0e2c66109a906de10d84a6807705fc01d407180e227ba0c9c2ff0ac905460c98150835f1fd4369411586e2045201bc2eb006d06563738344828b1ff40a2402d805a27da0c5c5bd0dc21492017c595005e0a920c3c21b09a9021e4f88c4b0a1a021a0bbc287001631142ca416f8cc2135414389f1189605bc1da829f188a3164323416f989627c400585970b2a143461b8c4282db0474421416b83fe07ec0fe83a882d31dac29c416793e609e41c7416589860aa205cc4770b5e02e20b1c9590a290576262876a82b7134c4f5415182a20574209853a82b307b44f7414d8c8a34742b9414b88da0afa0a3c555077e1b24200403588de00d2055c9f30d1202aa0a2c6e9104d048e2908654824327cc244859e81af0bc4278844a81a7009c16940ab8eea27ca054c02705b5028638f89f0813736044278d828133347408c85b510aa11ca044c085059500fe358871a806b0f9c156402f90621262016c48514be0e0a013c02704c6048c017808913de1b743e08d091c4200b46ac803f031635b412f825104ae347404c8d970f921f1c4f8823f1c9e00d42bf89ea806b143c14f8bfd056a311461b8831001616541da85b507d622e44f78de7006a01c4023833108c1026601780c3014102264fa87c0807f27c412189eb024100b601f802d023a27ba01fc02d005e098c4f687c113ea0dac4f7402d96c200b44f480c313d6225c44f8b75005e009c1f981231ada097c12d825104ae098c4f8823f0ede198426a828700160a7c622859517fa27bc45c8e211a3a365c2048dfb1bce393c3a6847b1ab21f044fa8d0901121a244af83930bf60aec32d85150f920a443e587c7186e18ac1b4848910621f9c0358741076a0cc43a9874505b20f44277833b095200fc02140898a1e1354143800b053e31142ca89ef1172365c6f3803500e2310402387d3076a) (ReplayFast.packedGroup 6 0x1442116c5710ba2193a0d8c5d5070a06c2113c05d0949077e6f3840907da06c63e781af876612b417f829882cf379c204841c82570bec1ae400b801606c44f4875f0b5222e44d4895f0cbe23b44af88b913d221f42ed811b08160d144bb812b129e1a1415740b58ac627a2005c4091bce27cc0d789f7016a13d46cb8bfd16be2fa40888417038a07ac4f789ed03da0c5c0058c7909320c044f48d59011a27ac5ba86c10f06181c6b68d1d0132143c3d6825107d601744f887c11a12193c2b88d750792312c1c2822d07da14ac1d9857b09460a6205ac8b913d606bc4fb89f30416023428789f1035e27dc0b387f9016a27a43c18d6d0d82365c5fe8b5f17d2044420b81c503d627bc4f681ed062e002c63c8499060227cc0bf887d1ab21e9413682790b06011c14d8c4b16ea08b4303822102321d2424f84611bf6131c167869d097a089c250876b07c60e8c17a826a82cf02344f480b50a1e2ff45f48111082e07140f589ef13da07b418b800b18f2126418080991a3a1e0c6b68d97035e35646f384090c3634243df874907d601744f88c4b0a1a09bc3d8864f0ae235d41e4838507da0ecc16e822d05fe14ac256857b109a0f6205ac9eb035e27dc4f9820b1352379c0b387e907ce35b442f81af0ff227a4360808d05ce143c5fe8b5f17d2044420b81c503d627bc4f681ed062e002c63c8499060227cc0bf887d0b5235645ba82610c0e088408c874907d634743b385711aea0f2423c82d713ee37ec05a84c7059e05d40ef839885af0fec3dc87871b02360c2bd880d0a560b5c314846c83bf0a740ef4167835e27cc4fb820b13d221f44d4861b0cf200ac4f789f313da05fc13a808d05ce06bc4fb8371087a059a1dec4850f5608c20b3c58307a6059c35883bc835f06bc4f844a58c7e0e141fd446193d216a46ac8de7117226a402e83fb070a18fc1db8d811b0635d442b857105f634244ae86290bfd03be4f4887d08c203ba1fdcde708120fea251c2ff109a0f64256441d8c9238542ec841d094511f64d2847c8947129425182988997051421d437b828a0dec02644b19c2a12c21fdc5d507f513264f587210a9210ec329846681d71dbc07543bb93d227ac360842f0c9e34243e0421380ba0e1410941498af205244a387c9077503f64f78bfd0991036e4f985490876036c07e868f024113260f68676882b342431c42499aea0f241c2844504271f3c1f683af095a10520e7c9f309ea05fc105827904921782065cd7507920e143e780cb07660b7417f821309590436083810d039d105e0e2841713dd0a7e4f78187053d107670d841c8963386c26c43af9c320eba256ce190839129e6f785808443344c11044a59c42145a1d9ce210765128e7108584878b1af41e2423184620f121f5c3eb0789127e35e85c6893708c42e3448f8d7a1722242c2310b9107760ee87d2862f21c43e9414d829a358a0e5c1cb1ac505660ac831683cb12240f24433886627ba154c2a913ed10b621689ea874f0e9c4f94297852e27ba0d8c96303610566123815888ff091c5fe84cf02b227bc36886a1006d11f6442895b0a65118623089e888ef101c36e447393d221f43f4811b0d710abe3e4887d08761674157446d90fa1edc34686ec885f30dc4f78b5f038a2ff420b8c3f16ea0a0418b41df93de11bc0ef842f096511862a38616848f091c4f741e397d202340f189ef0aaa0be440e43138a9a025a0a5c29b0992052a12dc9ef17fa096a059c0b3000a0c4a130c9ed13de07b45fe8be918f209820f1cb5f13d227ac5ba86c103c50c5e18b81ed0545096e0f6825a84531f3c114421593ee26c445d89970fda0852224c1ed13d910f614d8716814f029c4f544218d8e10820a3cc3717ce312c0f189f113da051c33b40e38cae038a1fcc3f913e510ce5af8b7505020a5a218c83b13e5038e34280e281672f9c5af89e905d602ca1a8c2cf0af20d42162c2c5034510ae16784c708510b8e171852a854730dc5f381d9187e27b401b82df0f621b1c61b82a30f6210862a98382881b35d41c7857087f31d44344842a84db09b44f943d784161cea172c1fb00150b2e33b852a8553264c29642a18e9209441cd838f103a1ec2140cb5f054227a213fcc370c960eb415482678142183c37a42299c320fe2057c21d015d089612c8208819710241f640b384fe078a003c62f000d01c6038878913e1021e4fb8801119a0f5a038c3a113e6099c2798e2105ca128c05989ed02fe34743e089f51a1205bc28785b50ad2365c00689a91bce1f2c2108be916ea06dc0f5828103da27ac63c89f1010e08e424c843b0f7e19645fe86bd0ec621c439c886f044a10242a189330c621e740158509019602ec12a85e500e237ec41585c900ba17541d9829905fe134470c87cf070a1b546ac8d6081970e8405982e5135227b44f9817f13d627c411c843b0cb21f2c3e089f504ce13a42708543126618c43ce88d311da19bc2048d1d1a1231e42108be916ea06dc0f5808709321efc28781ed17fa1d8c438873910de0894688816f0b6a1af43e487c7108e13cc710849f094615a46cb800d1bce0a0413b83750866032c1d485c900ba08a447e85e509da01e2114cdfb0baa0ecc14c82ff09a238643e783850c2a08a2133c3a1016627b44f9817f1a3a1f044fa8d0902de143c2da85691b2e00343e487c705ca))) (q (ReplayFast.packedGroup 6 0x27c44f78069022a002c01684bd08f6160c4f489eb01621dbc21f8443080e234c4f68183011a115401f89e913d627b40588113011a0f9c03089e913d61dbc2db80b10742002c04689ed08aa0be422381a300a6015c02782d104660ae40ab826b028900fe04a89470f8e1f2449a865303ca04843e6846902ae10f402f8633007d0226243870313d227ac05883a110fa002c20388d313da060c04684550226111c0ba82d1029602543e387c90cde194c0f2867308ce055c044812e82eb27a44f580b111a61c543d4843a82970f9c2df87810d320c12089c28d04f2044a0a2c1e50f8d047e046850f1a3a27c44f78069022a002c2038dfb16be07144f489eb0d822dd412381eb17d207744f681ed05f205dc2048de71ada27cc63c85910f4a12643038d97189620ac18081190676110411e863f0ece01741c285710baa08a208ac9eb006901a64f789ed00160dac046403593d226cc140402593da12541d481550c65002e3e5800b0f1227c2005cd5900160094307839713e210245af81c5186e07ec04689e913d62dd436082471062143c4f78069047e03ac13789ed17d21e9419b8c7701b608943d8802f1ada347404c8bfd01fa0cec15283eb0ae235d41e48115059a047c6ac808d004a143c4f4800b13e227ac03480eb13de1e9463b8d1d054a15c43078b5f16ea1b041238c37072e09bc19b87b1038a07ec41882250676036c6b68d75079200bc04c83eb13da2fa407e8115059a08fc01a8dfb03bd047e6cb87c10596052a08acd590f0e15ec29587c0806b27a44f889eb011a009407587a501b60dc41f3876f059e131c01a839900be0a74291886080d327bc4f5802503b602344f489f30f4a01a408f878280d335b45af8b7513d227ac3608247038a002c61b81fb18f200bc418849913de023401289f30f4a10bc08c8d591a3a0cec1f5850f03b6102408a81450c7e05d401281db13d627bc04689f30f4a051408a80691bf60bea0bacd9707760e142b882cd1aea1dec0a5cde7035d05164f4819f12be27c40048d811b06026c249840310a61b3c313875d0a6e0ee2034c3e713e613d4046846f059e052c1598068822b27a44f880e3028a10ea034c37113e613d41058583098e00a434e815f0bc201a420d82e1037609f410f822302f500de19b8036809b31dc01bc25903fd00964f88789006e00944f489eb0f0627a44f889eb01d6098201bc9f1004a00dc4fb84810c1500de01289eb13d227b41008dfb13e222e43c1810d099200dc0e789ee806f265c026402593e21e2404682011bf627bc2378037098e0b94157800b13d227c4055820b13d603ac16781750ff20de41bb81150af20d440c88349069a016c01285e5084612d421884c1060d05d64af8dfb117202344f4817507e615e404a87f70cae0b541dc4307897a1ac2172c4c706e20f9c0ba42af806e27ac157403793e200dc3c4423987360e3c40e403793de08046fd8239060e11bc046850910562d7c0e2800b186e07ec5ba89e913d61b04123883105ca2fa401b87c313da07b41128301013234742878d971ada10246f38d59047a01743e08d090f7e1d2431f8385035e1dec6ba857100e6193a165cd6d0ef6213432583ad0af607c4165430793d227ac4f889b30503132c4cb87f50dce19fa11cc2011bf6131c0468371059e0f9c41085bf13dd0806100878913e1080611c89eb13e227a4075820113d227ac140878285eb1e74304428184720804130c2bb023f27ac4f4887d0d2e27c408689f309ea082c0d5842d0d9e0db4294811e8473080417a808d13da143c4f489eb0f06142c6ac8b5f17d227c40e2800b186e07ec5ba86c1048e20c41728d1d021a1f042648d0918f20a041da849900e615c42da87ad06761b5424789ef17fa09840f680610a560bcc6258de70afa0c1c23c823885eb27a44f589f1132e0dea16bc2c310c90abe4f889e901c6132a152c9e916be2fa40058b7513d61b0403982d713d908066b68b5f038a002c61b81fb16ea27a44f586c1048e20c44f882f501d631e424c842f05ca0a9408c8d591a3a0cec1f582011b2e0abc046850f0f82342432785711aea0f241c282cd03bd08064f489f113d60bd407589ef055e080417dc00b13d234744f58d591ada2d7c0e28c3703f62dd4360824710620b9463c8499054a10bc08c833b047a18fc68e8d59011a143c6f3847903be1ee46ba85710c9e34243e042f593d227ac1578d59011a143c6b68b5f038a002c61b81fb16ea1b04123883105ca27b45f480371a3a0bd46ac82af1a3a2d7c4f489eb0d822dd40058c3717d200dc4f6808d0a1e35b40e281fb048e20c417289ef00e613e410082090602026419d823d0c7e0bec5ba89e913d61b045af800b00e6193c68487c085f715c46ba87b9059a077a17acd970f8234241da85b500e613e432782090ae20cec6ba83eb07920e1416681de85af03f43b3420187ce27c445c808d1b02360c32586f51056215c18c834d0b7e041402a82d104020ae2157c9f113661fd44cb867f0c150a060058b7516be27a44f586c100e609843b3426f97fa0a02136c9e90a8220fa113cde70756089a005c00b074102ce5fe8b5f17ce044405989ee82cf1dec0b342398812379c3c381af095e0c0a077c9e90ebe11f432f895f1172002443e89a9047203bc34b860d0d7506be1f683d9035d09ae4f5861f0ace) (q (ReplayFast.packedGroup 6 0x12ec02540d193ee26cc297813f07ed033e279878913e103260958c3716ea0a7c316811503fe07b4029402d986e00b2063c36d0ede13ea062c14308e90236371867e810f30dc085404f96ea013a007c00f0f8215a44fa402d8ae200b405a400f86e227bc00580e5001e034406784390281003e0078087018a031c00584f101ca0324317810504160ccc132811d13d9003e005808d089a27ac08284f101ca00944f487cb08be186400788d3080e104449e82e104d20a4c4f8408793de021c082800b01ca082c3e581450292021c082800b09e20394105808d0f96104420982e101a61f2c00584f101ca104420982e1010e0234139827d079e0f7a069c3f504e20a541e780d282930e2425e8141001613c4072820b011a0524139827d079e0f7a0a4c271052a1f543174145810e041400584f101ca02343e581490822104c17089f1028a09cc13e83cf07bd05260438105001613c4072820b011a1f2c36e81f30862113c1e783e102820f32043c105001613c4072820b13e2052400584f101ca082c2c189e901ca00943f6899710fa05c40434149829205140b24149801613c4072820b0b05051600584f101ca082c208841305c20a1c1fa408793d609e44f6828d010e0d12082c00b01ca065c4f74087820a021a09fc9f713660bda007c19d001e004c27987f2825701c4019412393ea3424287816f0b69047e37983610475042e08584490449046e5ba8763066d04565ba89eb186e00dc3d884cf022702843b8410b986e15842108224820f27b4144845d10da0332081c9ed14021dac22c81b881cf000405340e593d227ac01280db13e1021e08189e88067021c00580e713e613cc046802513de041c1b580330822104c072410793da26a44f485a90ebe009443e87e9023605c41a240cb8f9e032a073c9e90e9600942d489a908e6039c4f84103820e0c4a043c087004903be24f86a70935032e1d786490962032a071c3ab0daa01741c285d50f9e0ecc25680cb85fe0a62044c64f1ada0222038c07113dd02d63b3812b10aa15c204cc9f503b60c6410c832b0f3a117409f40898112041404c40b38fd21942057cb61032502ae02e8d5906761d9c2b880ca8137365c2da833b07d618fc04d40a59ada35646cb833b0c9e0fac04c809b80ba06c204ccd6d1ab218fc1db840d0ff5025e6ac82d901120fac10940899ab20b643278d590c7e0edc081840280d31d8c01b40578daa0c541e4404f899e013a029cb7517ce1d8c175804f96ea27ac4348365052d012e33184b4804b00943c489f0807309fc20f802d8736042c11c82da804b002c01684f313e627bc08e8de713de0234005802d13da11ac174850f09e631dc5af81c513e60e8461b81fb17d2076401788310932026468e818303da115417c89f113d221f420484f11b2e20e426e84e51ada27ac5ba87c30d8200240a4803706d21eb440e8c4b03c61d9c19e823100ba2ff415381cb1aea0f241c283ed007236046c18493013600940b5849510a608140dc81db00960ab404b40398ef635b41ec83af05320bfc2078e15094e1a2c3aa402d838a00b410589f313de0e8461b81fb189627c463b800b011a083c10883250812379c6b6823f1a3a143c23584770dba05b408e85091bf610e44f68be9014a048c02d825b00720c3c017862d0e362ff4104834302320d5418c87ad10562074184849f0aaa1d9c19e863f08f217546ac81ed16be15c46ba87b90f9e0ebc16e82ff081e385432483030af60a9c5ba403f93e602c4125859e806b122405781a0805b00b44f889ef0016047463c8b5f038a27a44f586c116ea091c0f580ef186e20c424c802f013221f434b808d05d211ac28480ab087a34740cb88b912be10246f38d6d1ab200fc2088413080e37ec01a804f068a10043fd85f508f608f4254805305460cec31f84790baa015c1b887f9063a21ac02d85350a7e24f202bcd6d18f22d7c0e2824703d620c424c833b0c7e2f9c6fd808d00160ba428784091bce160c62580b317fa15543b385711aea1ee43e783af05ba0bfc2078e150c921dec1818d970af60b8415381bb05a607e441e403f801627a40558197023a10c40cf887d0d2e0aec235843d011a0ba400488b912be1b3422583450f9a1b3c05a86270eba00fc3a684bb089e080c1e884a911de1f2432b881510361c12029c15704f21aac35783950455013e0058413082227a40cf89eb0576002445c895f0156041c36786270eba0e44170804f112e0f4425486570875013e4f4887d13d60aec08380b512be09ac435821d102a205c3d3403f81c610ea016c9f113de01a4005841313da27a44f5808d1ab22ff408f876f016200b418e843b128e016c36f80a9031d00b6005893d13e227bc03481151ada34745af81c513d227ac3608b75048e07ac5f481dd02ee27b40f68bfd032a1f0c6ac811f074230dc112830100e61eb42d6833b07d621f4046850f001610fc22184071bf6060c22a82f90812379c0168487189602241f98369103a12fc3b385711aea0f2423c85d510c2365c1c287cf075e0b7417f840f1c2a19243bd884d0c961fec2bd85eb05c500b64f489f113d602c44f783a100d2002c21f84430012101c469808d13da115417c802d07e6225c1b4803f13d627a4058875a807f20cc22381a303ae014c02b804f05a208cc29f82b902ae16ac1368144805b) (ReplayFast.packedGroup 6 0x27bc03387cb066a08640bc88b913e206c4060808103ae010414481c302560f4c1f381850302069c34382c906de08cc39d8347046e122c0e8807483871d0c1ce81570f2612a42fa87c910c227ac21381e48377356407141b78f8e1f241e5848901f200fc4f541b3801e1f1c3e4886113d6048439b8116836327bc3e08179001627d445c89f100c20f5400780410512177c0d889ea819b01842ef83e70f3a0e740c082c9019a16fa0d8c76f0f961f1c3e484890242179c0a082f5073903360aa834f061a03320d7cb61009d02860958c3717fa02842aa82bb04ad06a66b6882b0c7d068616c83aa833f0cf41de40e38c9e15c419d80e282730e14096410f8346043c1d6849f067a04e2055c7ad1bce1d2409283eb04fe02aa0cec31901020d544f58041051227c40b980b3027a1c820cdc9ed02aa20220cac749047a04e602e8138815f2ff45f38763036e04ac61b89ed032a04ac61b8bfd18f231dc2bf8009015d065601b82a300120fe45b0413b86b604ea0aec4c302b905063e88689037d04e63a78140826b04d409c8102832711641e3407793d6002c44e8721027a01da0c7c95f03660a143e58620831b0f540208289010203e439183c1106d060e3d8848d18ee0024434417b87b610120bcc7eb070e27c20bbc0410512060c17484550c2104f609e85e301e905d6344828913d905ce43f83d5016505c624483a682d30a240f4849c82cf27b41448183008211540b440cf89d211c421e40598416033a025c0590095045620b8114809f013c2194165840e27ca0acc15913dd04161058104806700cc0d440a78416029c1c440878256021a0a7c831005e097a0a2c2bb035505062ea8141095a051414c414b80b6066a038cbfd025630dc0fe403380e200ca0a4c0710065051605382fe818b029c06240cb814e032a071c0a701c502ae05380aa812f029c04b409b814e026a052c0a70149050605383b2827f029c124412d814e06ba092c0a7044d042e05381de8053029c0144109814e13fa083c0a70b05041605385d281cb029c3a640c3814e0c8a060c76f13d5029e4608997014e27c205ec4e1051d02363d187450119029e4d9860b065102360bc851c80fb01c4019407980be029a016c64f0059004e00989f3001e27dc3fa801313e603940c6800f13ee27c44d984f7018620bc460852e802727bc04689f709e203940838013002a0304072810713e202344fb89eb0ede041405e8079053a01f408b886080fb27d408488d301ca041c4f8808d13ee27ac3b78105017a01e414e81c7001e21841ff83fd0b3e0f94096812512ba01f2084c08d13ee13c41274107811a27dc27880e505fa10e412740f78202189407b408d93e21fd404641058ff20dc44fb88c1027e27c2072c025042a003c07240dd84f6114a01ccc37007102364cb89b3011903564af810681a7179421540a39aea312c1164009801227ba035c4bd09760342025c0630c7608cc23d8708801307b44f6800900d6248c0f8804b1172257c095800b04f61b240eb865b105212a423d89f702ae0f5a004c04b03da27b406a88b912be37ec069812b0016303c60886cb03ea07e425b8397077e00841cd82c3070604242a980a30f961f243e089f5063200341a788651ab20fbc1f189eb01ba30dc5fe81fd13da22e45ba829f106227ac0058d1d024634246f3895f072e0efc4158d97181e304436586890d0a1a5463c821d095212642bc872b12422d843a484e305460eac004864f00ba31342b880530daa15541c2852b0f9e15f40b340dd8bf2253c38d89770386073408288f3124212ac1a0820b10d6109410e80dd03aa02ec013818909f60af427086710505028e0f689ed124e22e44af8c1101461a5425440a3814607b44f6892700420e0c02588b90586257c069800b181e304436581f503f212dc1cb87c10f9217e44a789f50f9625dc159871b086a1ed40e181cd020b27ac3e588b912be12a432b843b043a17cc27184250b16085c15487311402138427d40d5809607b44f6810501aa1fd4085895f11820904484894e8217035408281ed13da304434d86950fea230412088fd0951035606a87c113e9035606a89ea820b04144fb89eb01ab131c10580d503e20b1c0f689ed0706012c0058c0f182207d41cb83bf08de003418c87cb056610d416287b5038607340e4842501ba02ec02485e509f610a4270804481bb09ec1ba89f081ab012c0f689ed0d92304460781f503f203540f689ed004227c44d9860b01ba195c1c589970cfd0376460895f02e601aa06ac00b13ee01ec0eb8105059e11bc4fb820b001a17944af80d501ba0df418e84e909c20acc27f8a00820b27d43e040d5829e22e411a40d3801e27dc46080d513e1033e4fb820d092226cc4f8404b832e07b44f68c11181e07d40fc80cf00961fe43fa87e913ee009410588b9023a13ec36181cd017e02ec1c685d308f612f432d866900d60f8c1af81f681a30f8c22b404b80960094068800f06cd0346025802513d227ac44e8496809727c406781ed13da034c068804b118227da069c0d311820342069c9f70416047436140d181a2012c4fb89b30a5e182a068c0cf03da27b4068820b023a1b0a025c027017602fc23580cf032e07b44f686c91822303c0fa81f9072e082c21e843909f607343e089f508a20ba438d895f06ae0c64358866903ae)))) (q (q (ReplayFast.packedGroup 6 0x2144f7803d852227c400387c1117200cc3e3894f0d1e1a44125821d007900d614889f1000e002c1ea82e713de11bc3e088b9072627b401987c7129e00d41258863010a00f201ac9eb0f8e22e44a7868f13e21a4401a848910c2092c0bc89ef00560e4c4f6800f000e00fc2de85450782056c1b185be807b062c4f540338016010422e80d507860caa001c9f1038e000c4f680318c0a10ea001c7c7038e10ec0e3824b13e205e403e800b00fe084430288b90dbe1e2c097847b000500ae005868902ea27b43e8819a80430eac3d583c4800f05e400389ed1bce2f9c184864b03ae00846fd87c102920aec2048bfd00e2342461b82f102de00ac6cb87c90f8e34742da89f1006200cc36388310932158463b8009023500ce4f58b75015e3564071403197ce0762015c00f000e27b434489f101821f243e38768804300844fa87c08043001c4f689f1098e1a2400589eb0ede0b3c0108049015215dc36f843a8043001c4f689eb0ede0adc45c800713da1a2400589eb01ba1dbc04087c901d603ec3e3806300a204dc03284890d7e1f8c3c687e0800f05e44f587c113ea001c1e9800f06e2002c1ea828901020104010801f0f8e1f2401887c10056001a018c9ef13e21dbc24481710bce00fc0c680f5098a130c09a400793d600cc45c87c113ea002c0a4828902f2020402087c70f9200ec4f8876f09120484054807b000e0b244f782bf03aa054c21d82330162018c07f400780161f040a489f5051205e43e387c913d600cc01887cb117200ec04089f1024202f43b7848901521d0402089ef0bce0d3c0678007046e0d2c32e822f01fe0c2c18884bb02660ad2018c9f10292002c45c89eb006600ec3e4803107e621ac10e87c70102122401e847b0f52049c001403d825e094a01dc7c90f8e016420c403180661f040a48c3716ea061c0fd800b13ea34240b789eb0a1e34742da88b90512365c04080410612192c010801f10fe21f409e80f501f22d84031832d01be091c31d82331062379c23d8d590932063c3958be90e920b7c247815900ba193c2b880310e4227c2018c057070a102401840338f82052461b8b75030e07ec00589f51a1205bc4f5850f1a3a16d414486c700821a243478be90cd627bc5fe8de70ec620c40f683370ac21cac21d817913e21dbc5ba8d1d1b2e002c04083090042007c05885bd16c201cc327833d033e0174019887f027a03d403b8d590a4e01440328d6d0ae20fcc1828243027d00ce6cb801f003202cc0d48385081200c66b6864b025a1dec6ba8d590ae100ae005808113e200ac09b8720805727c40bc800b001e27d40b980db0e45000e4f7812b00161f044fa8041051205e40188003003e008418486c713e200ac3e8875b13d602c45b08b75006631dc196820b019e02f43c8877f097604d2019c9ef02561f044fa8de71b2e34746848071186e19ac4188be917fa04440f68337010e1efc287812300e6193c0cf805d067a13e420485550a56053402b8385025a356436d402b8062000c3e487c71b2e1f2c68e89eb16ea002c4f787c113ea05e44f88121025612243b785e7019e001c006807b017a082c05486c7081222e40388c370cd620c45f481ed17fa1d8c19b80870056312c0c1402b801627d402080330256002c040864b1bce048c4fa850f00820a24684845d00560cbc080879d0096253c37281ba80670cac27383e903720f6c18e81890ed6024c0844007817a0204010801f00820a241ac8357046e00cc25d8103026a1dac003402b8a1e0c6c6ac80e31bf6050c0e9400380621f243e387cb0f82102445c8be917fa27ac5ba87630056000c01587c102f227bc095800b13ea22e420487cb00621f1c3e489eb17d22ff45ba8763007627bc038812b186e19ac41881ed066e021c6cb800b13ea379c0208289003a177c001868f0fa208740cd839d03461e7401e8508807701041448023000a0b0c1aa834f10ca27c4244876f0242179c006803b03aa1e2c0c48157049a199c0df845903ce01aa01dc7c90f8e1f2c21d821d006a16f4435887f00c100ae01887cb13d61f243e389ef00161f044fa88b900820a2434787d112661d6c10e819b0f9a0c6401582c310ca27c4435876f006a16f443f8117013206aa015c00b0512066c02085df03460e741b98508803b0ddc00880150016347409189f50a1e01046848c37003a008c1d682c1057a0d543ee85e51896139c01583db07ba37ec43484590f6a35642fb848d01c5000e4f78071025630dc335883103da0cdc043800b13ea379c68e812300823424033800300360154284835b0075019e0d187a5024227c201dc3f1086e37ec195803b02e60134052406193ea0c640058041013206ac001815b05ae068a018c7cb13de002c3e089f511720104144817906e20f5417e806113e200c4106821100ce04ac0bc8031148e08343e0800b13ea22e43e589f107aa0dc414481d7018201d44fa89f100160f540078041051206da03ac2d30366218c25c89eb0bea24cc3ad88ed0b7a062c0ab808307c9019e2ef80cd0c1206f40a084b905a500c64f787c102f2002c4fa88b913e2010414481b103ae0304018879d026217d40d94031801605e41b881b1067e27bc09580810f8227d43e589f107a60f54007828904320cd41ab806702ba06b4119806300621c8c06d89ea80cf1f044fa800b07aa) (q (ReplayFast.packedGroup 6 0x166f3800f1b2e27cc00184f313de1f040058d1d024635646b682bb0dea08f402e83191a1205bc20487cb0a1e002463c807117fa01f461b89eb16ea16e414f8831093200ac014863f1bf60e1423783f1025a142401e805f0ef6068c6ba80050ae2193c4f88037099e1adc5b040299bce003c6cb821b0f7e0652001c03113e6082c4f786c3017e02ec001846f0bca00a406180c5059e131c0c888b902c214ec4f6842902ae257c49384a8800731e4007807d186e01c45fe803113e6082c4f786c316ea0a7c4188499005e143c4f580bf017635640048de71b2e37ec20488b9000635b4067802d0066065c228843905d210c41b580e50d9a112c4f68be70976196c22682bb0ec6113c31583a9006e046411e805d0baa00d44f780cf0f1e114406882e9017e02ec07086d705660dfc1c08104806b2d840a382210e9218fc1c280cb0ef635d468e80b4806731e4007807d186e01c45fe803116ea0a7c4188499005e00cc08c80031ada37ec28789eb1ab2365c62580351b02360c1d68853007200c44f9820b13de1b0c28780031ada00cc01a8d811b060ec440283ad0c96312c0678dfb04f631e407480e1007605fc05e827500de05ac0c981c08077003c03e8c3700e22ff45ba829f1062126401781191ab2365c5f387631a3a02aa01cc1a516c2133c68e80aa806b31e4007807d186e01c45fe8b75053e20c424c802f081237ec6ac8de71a3a026a019c00f00fa000c6b68dfb18f230dc0388bfd16ea0a7c41884991ab2365c625862d0f62099c0a7812500561f02016c03113e601f410589ef0d86000c0678d6d1bf62ff45ba829f0a1e002463c8c3708d6118c510803302fe02f402082750752312c316802d022a1ec45b086c70c1e091408f85f701c203440bd82aa806727bc4f9800f00fa11ac63c8c3700e22ff45ba829f106212640178d590012365c5f38763006e04646258d1d015500b62048dfb18f2003c03e8c3700e22ff45ba829f106212640178d591bce347404d4003881237ec63c800f00fa30dc0388bfd13e627bc5ba829f10621264017850f13d635640048de70a161e0c0488b611a12086c001807d186e01c463c8bfd006227cc10589ef0d862dd414f802f1062126410d84091bf6143c05f80bb1ab2379c62580c900da00b2001cbe70006044423580370059000e007807d186e01c463c8bfd006227cc10589ef0d862dd414f802f106212644f580911a12086c44e850b081237ec28780bf1ab200246f389ed17ce044401b802d032e0ba400184fb02ca27c41b68151021a10b421281448063003c01289e90f0627aa015cd1d005500b60078d971a3a038a015c9f51a1206d200ec4450f7e35b40078d970c9e043c0ed8096802f1efc61b8337006e0a84044401397fa0a7c4f68be9002d003e00789f300260002008cc4b186e014c008401793de2ff40f68068802727bc00789f3002604744f64015835e1552008cb7513d615540898146800f35b4003864f1aea1b6c01c877b073e2122003cc37006e00b2001c0150022005c3c2841105de005c008801508a2022c047846b0006082c4f8820d074a27aa001c003023a27cc2798105032e029c4f8833113d610c427d84bb018e170c18f8321061a0c6c05b850104c60f8c1a9400388d6104417789ed0e02115426d804101ae055427989f30f8227ac0ce81730655000600087c113e900064f789eb02f20004344800b13e200c406e88b9072625dc37087f702c6257c3b7803b0d2615dc3a0800f011a24844d7899f010a12a447786bf10360ce2000c02b1276002c4f68289006627c4003800103aa05f40a9819b02d21f0418c81a30f921f2c3e38035043a00f401f8218800305e403e800b1bce01c461b866b106227b40f68be917fa00cc001800706fa00743e489ed0006002c144819b030200043d289f1024227aa00ec3190086012422287c109ce086422c845b07aa0f6c6cb8c4b0c5a1c6c3da805b0bee2dd40c485610ec60072015c00b13da1f2c02880030f9627b401989f1000e1a3c348802b007a0134025800700560c643478691043a002c020828902a605043e087c70bbe00d410c83d510fe0b0c37e40518f821f1c3e4805113da002c0be88b902510146028815501aa22e44a740518066000c003800b063200f4021804909ce086422e83270fee00fa026c007063200cc38d404b80be016c073818880930af42f4809e808714240d1403f80160f5443f886a807b0fcc09d82b0806b027c2f6807880671f2c1488035006627ba01ac9ed11720e4a019c03f006a0a442378dfb11720e4c6ac8043052222e41c9800b008200d44f88007006603c401e800b0082001c347802b012a0c6403782c310c900f614587c70f920354244815702aa1e2c18c806f01b2025404e8864806722e43e08291000e00f4019859d0f8e092c4a7404396c201f40058de700e230dc335883117d234743e081231a122ff40f680410512365c2878111066e08943df874900420174085838500ae15c432789eb006e013419687a502fe011c5ba863f008635b45c5817301ed00fe01a8d970522143c68e807d186e002c6ac8049007e03b40798b8916c207140fd89ef08de07b46fd87c111722ff46848123072602b45f488310222379c19b82250f7e1d24010805d02160e1402b85710c9e010c5ba4049852227b445c8392807f) (ReplayFast.packedGroup 5 0x27ac5f4850f1ab200246cb850b0f82342468e864f0ae2001c36d88490036312c050400d9ada011c11e805d001a27bc4f9800309e6002c4f68b7513d61e945f4800918f201f407e85b918960282006c2210e9218fc1c2812d0ef635d468e80b4800b27cc00184f30016005c0048c7917fa003c03e82bb000a00344f58b750f062d8408a807d186e18b423f801918990036002850b13e6000c27989ef001e1f040058d1d0246342415d84090f96143c63c807d186e01c400b8831093213842748d591bce2ff46cb80e30c9e37ec2b8846f000e1b6c167884913d62dd4159878316c200744f9800309e600140078d590a1e27bc3e08d091a3a193c2b88d970812002c091850b18f201f461b8071002e20c424c800713d61e0c5b0889d0db621243e58de701c637ec237850900221b1c63c807d186e003400a87b1189618b200acc7900fa30dc03889f3000613cc00688310932001428587c11a3a048c68484090a1e35643278571000e1b1c1848005001e1f046848d1d0576143c6ac8c7917fa01f461b8d970db627ac424878318960052008c7e917fa02ec12e8255007e00444f7846f008212cc0a187dd057d007600d8be702fe09dc4f88c4b021a18ac0278555048a047c17985f70ed6064c0228482803727cc0048c7917fa01f461b80b913e20066086862a802f2ff414f8b74801b2ff45ba829e800f34246f3800f1b2e00ac0d0805700ba04e2002c9f3000613cc00787c11a12347409184090a1e356463c8de700e22ff403e8c371b2e35b45ba829f1062126401587bf004201740028019003e192c36381a9070a04b4051877a800b31e403e8c3700e22ff45ba829f106212644f9800309e627bc3e0800b117234740918d0912be00346f3800500360074007807d000a183c63c8c3700e22ff45ba829f106212646b689f3000613cc3e08d091a3a048c15d84091bce365c0118007052201f4002860f17fa2dd414f8c79186e37ec37280170f62312c3164023812e1ec4625862c803b06641dc81c7003a01f43078bfd053e31e461b87b1189618b200ec01d1bf611bc0af8017124e034a00bc7cb13e6000c27988b9001e0b3c15989ef02be01f430780231bce365c3e0800b1a3a048c2878d0918f230dc0388bfd16ea0a7c41884990f7e3564015802100ba27ac6b682bb0812138427480890c9e0e142b8812d1aea1b6c3bd88491b02360c2aa8853100e0ec40d281ef03c2312c14a804f0d620d445b040079bce003c6cb89f3000613cc4f787c11a3a048c2878d0918f201f461b807117fa2dd414f883109321efc6ac802b00420174204800902fe2f9c3b18037002e0e140968c4b000d))) (q (q (ReplayFast.packedGroup 3 0xc000802513ea1144002841313de082c13d8197004e09c414d8439063a01ec083811d13da059c1ed8176800b27bc00180010f821b744fa4003800627d43e04003801e01f461b807118f227cc00184f30016005c0178831093209ec6ac8de713de365c287800513da1e940bf89eb16ea004c08c800716c21e0c6b68d1d06761eb4010805d081222e4023863f070a04b43bd8d750f821052003cc79001e01f461b807113e6000c279800b002e20c424c802f000a27bc4f68b75002604640bf87a50a1e09ec6ac8de71b2e102445c800d081231e4007807d186e01c44f9800309e6005c4188499005e00145ba80130232) (ReplayFast.packedGroup 2 0x27d43e04005800a31dc03e8c37000627bc000811d004a27b4144816d1ada0be40cd8465105637ec5ba80131ab210246f3800f1b2e000c4f78001023a19ac038807d186e053c68e883109321eb4077805d0baa143c128863f070a032c3bd8d750ae2193c68487c0800b1f040018025004e00044f789f50296)) (q (ReplayFast.packedGroup 1 0x63e5800f000627bc000811d13da05b400287e913d61e0c32889e905da0a240cd819c800b000c000800509e61f244a387c713d604844f84005800a) (ReplayFast.packedGroup 0 0x13e21e2400087c113e9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a008204800000040000400000000000010009080000060000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a008204800000040000400000000000010009080000060000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a008204800000040000400000000000010009080000060000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 54, 79, 84, 87, 100, 154, 174, 203, 206, 213, 219, 229, 231, 235, 250] 0x40008a008204800000040000400000000000010009080000060000040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
