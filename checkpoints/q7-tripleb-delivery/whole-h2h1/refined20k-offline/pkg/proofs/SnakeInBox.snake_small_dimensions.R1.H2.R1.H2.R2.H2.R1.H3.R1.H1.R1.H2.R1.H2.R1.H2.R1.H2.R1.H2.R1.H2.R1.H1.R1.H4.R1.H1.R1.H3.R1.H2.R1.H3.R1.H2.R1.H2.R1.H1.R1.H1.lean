import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1aa1742c855) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b897)) (.fork (leaf 0x1da1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc558a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16224447889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x15a29451825) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e434859) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x124898))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c470881)) (.fork (leaf 0x13e26c4781f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ea1d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8569236)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1c61cc33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da3ac568ab)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61bc35863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc8589310)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21642a849) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23bc678af)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b42682d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e63ac71863)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4561234)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619431823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13625c49883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61bc3686b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c631461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4778b1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc588af) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x6704e)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de39c53867)) (.fork (leaf 0x1ee1dc39837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbd5732e4)) (leaf 0x1722dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xea1b434865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1be35c678c7)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0x103153) (leaf 0x121812)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1161ed)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xde1a433827) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17627c4d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1131c5)) (.fork (leaf 0xce19431823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e638c59873)) (.fork (leaf 0x1a22c448889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742681d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x1be27c4781f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21dc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xba56d236)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a232463889)) (.fork (leaf 0xd219431825) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b21642a849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13623445883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b45282d) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12b826))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f4768dd)) (.fork (leaf 0x14227c4d81f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d239c71867)) (.fork (leaf 0xfa1d432855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb6565234)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c578a7)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61b43584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x102a03) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc6d8623e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4748d1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3746d8cb)) (.fork (leaf 0x10116f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21c434867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104177) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10d197) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1da3ac668cb)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043c861) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xce595242)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd159b244))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c63897)) (.fork (leaf 0xe21b43282d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe619c32863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16224446889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c437869) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1021e42c839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10c159) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de39c6786f)) (.fork (leaf 0x1962ac45883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc39867) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb956b236)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101c7)) (.fork (leaf 0xe61ac31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021fc3d877) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x120890)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21842c855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce19c31827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x104139) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239c718c7)) (.fork (leaf 0xf21d432835) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb5563234)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1101e9)) (.fork (leaf 0xf61cc3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11f88e)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c631c61883)) (.fork (leaf 0x1ba1742681d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10e1d9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c45788f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21a433849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x6d05a)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x11d80a)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432845) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118629450))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043e879) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xcd593242)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1942682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1a433847) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17627c4d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xea1cc32835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b434))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xba1542681d) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023c4778ed)) (.fork (leaf 0x15e2444788b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a433865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5602c)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c638a7)) (.fork (leaf 0xfe1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbc5712e0)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d232463889)) (.fork (leaf 0xea19431845) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b21e42c855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15422843) (leaf 0x20230440841)) (.fork (leaf 0x17a2b44682d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23346584d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f81f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11b806)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c63847)) (.fork (leaf 0xe619c31843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1151dd)) (.fork (leaf 0xf61dc39853) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622bc568ab)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61bc35863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc758730c)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f859) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x11018f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x10616f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a433829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e43b859) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1de3ac678cb)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220430841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcf597242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1aa1642a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xe21b43284d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb0d5a2b2)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xd619c32863) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e434839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x108159) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1de39c678af)) (.fork (leaf 0x19626c45883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb8d6a236)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x10d1c7)) (.fork (leaf 0xe61ac31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc29833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1de3ac578ab)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61bc3584b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x420740c815)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe214426811) (leaf 0x120810)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21642a819) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x102139) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xf21d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4d62234)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431843) (leaf 0x12789e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16626c49883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c4f89b)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f80e)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19631c61883)) (.fork (leaf 0xfa1742681d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd219c32863)) (.fork (leaf 0x17e2c45782f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x6a054)) (.fork (leaf 0x1101a1) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbdd742e6)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de39c678c7)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043f879) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x108153) (leaf 0x121892)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43282d) (leaf 0x106605408))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1c619c32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436869) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x114a27)) (.fork (leaf 0x19a2b44888d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a433865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbbd702de)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232463889)) (.fork (leaf 0xda19431825) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61ec39853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61ec35863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21642a819) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19623445883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1da2b45282d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4781f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d432835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb6d66234)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619c31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1e61d439833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x10e1d1)) (.fork (leaf 0x1d61b43582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac7186b)) (.fork (leaf 0x10317b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc758723e)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3746d89b)) (.fork (leaf 0x10416f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x110197) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1be36c678cb)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2022043c841) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xced96242)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10f1ed)) (.fork (leaf 0x18624c41803) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1a433863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439855) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10f1c5)) (.fork (leaf 0xce19431843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16228448889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a81d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x133836))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xa213c2684b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3446684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc39837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb9d6c236)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19231c62889)) (.fork (leaf 0xd219431845) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61cc31853) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc9d8c240)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738af)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2c45682d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d42a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb5d64234)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc578a7)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61b435863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc658523e)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1141d9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10de14426))) (.fork (.fork (leaf 0x107147) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x73066)) (.fork (leaf 0x1662ac51883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x128649276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11d88a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d236464889)) (.fork (leaf 0xd219422825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ba36c668cb)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b435865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043c871) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1da1b43284d) (leaf 0x107607262))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a804)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619431843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13625449883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc3a873) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a432829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4581300)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2c4578a7) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xd219c32849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x5b036)) (.fork (leaf 0x1822844f821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c63867)) (.fork (leaf 0xee1cc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0xca18c22825) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ba354668c5)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3785f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xcbd9031e)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b21642a819) (leaf 0x124818))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623c45883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba15426845)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1942a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb7d68236)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c63847)) (.fork (leaf 0xe619c31823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17a2ec568ab)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde1ac3182b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021f43d875) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842f851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224447889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6589b)) (.fork (leaf 0x10716f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21e434867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43a869) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1de3ac738e3)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde19c17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aba17ec44d0ae90bee29583be85bb0b7479242f385ba3c8a145c6ef0da60a2a178c6fd13e10bbe29083c085ab2a0c16a42eb8ea21d22174cec509663b1a171cf0f0b423c4216ecf1f02e63c8216cc883107620e216bc78f0f1a056a16ac6d70f710b4e3c5878902b50b3e37a89f485971d045ae874285270a4c55742b188fe2c8c240425b84b62aca157cab512ca2522154caaf0f0e29dc3dc42a793fe1bd450f887f13d90a8e1e18b25077d0a7644389ec85371e1c55c42998cea2aba14ac2f505810a4e3c3828c811f2abc33a808e85230d4c1a781588107020c3308ab2851f11ec2418061095e0572133c35704cd049e483812712150a365578a790f710a2e0b2877f0d7e1ae2141ca5d149909fe55582c900e6034a13ec2c9040e0af213dc1650d7e1bec35c427990ae241a13bc2c1162e0aea13ac90d16ea242a139caab00fe0b2406942719312262c0ad426f92be259c562426d950e2aba134c91504d109ae4a9894d1589096e12d88f704d324640af426786aa0562132c6d313161ae212bc65f04ae2aca131c74b16b21d12130c6611556035c12fc10102b9097653c8aae84b72acc479812b11ed0966555842d00ea033a12bcaab085a020c067425587d60fa40ac41d583aa2ad2129c43b128a2ad2128c3c9079e0572127cf411ea106de0db8da0849b06dc6cf424b836e3672124c1b71b3503a60748cb2846f03a4658423381d232ba117c0e9195908a60748caa8333066465242258332328a111c199194108860cc8c9e8433066464e419b8336321a10bc19b190908560cd8c828427066c6404211833631fa107cc1f1851080660f8c2683ff307c61241fd983e308a0fdc0e3180d07060e08bf683ef07045fa41c5838a2fa20e4c1c517cd067e5ec81c9033e2f2a0fac1c9178d054e5538152811f2a9c04741f192aa2ad20f6cab512862dec4a241eb956a07564b2894083a31d2c5a5874883972aac01e80ce838f1b343a441bf8e9e1b0c39441b79b2a00046cb41ad931a263c0ad4025870e00941c7419b98f6059463e41999932326c0cbc6d9155d06566448afb191505f665a8cb701d705f437b8aac81d3329c0b38ca881bb0374629400b8016318c62980eb001606bc60f8c6301d230646148c3b001631946218c4c81d730b45798c2e81d3314c6078aeb1821002e0e580e9183e30ac0d78c1d038e30340e08bfd01d6065c0cc819b035a06540058f4f1e9a2e32005c00b173506560ca8ba8835b06dc5d9419b835a2f020ccc19b17a1065e0cb8be081d706fc5f740e9983e06bc07181c1038a30fc6208c2d185e30a460c8c1b181e30245fb8be901d2067c0cc8bc917962f145dc80eb176d03a65ec80e917a5072e6218c50839307245da8161176d07260cc8bb8835f038c0e38c0a81c707240e581af033e06645ed8bdd17aa2f245e58bc51772038c5db41cb838a2faa0e4c1c117f1071e0e381c5037e2fb20e3c1c117f507165f1800317c907065f8816317e506fe0cb81af17bd065e0cd8197179d066e0d6819b177d06b60db81ad176106de0db81bf1e9a3d2c5c541bf80162e620dbc195174d06be0cb819f1799065e0cd81971779066e0d6819b175d06b60d681af1e963d245c441af80162e5a0d6c1951749067e0cb81991775065e0cd81971759066e0cd819f1e923d1c5c3419f80162e520cdc195174506660cb8bab0332066c7a28f431705066e0058b90833306545cf4197832e06647a38f45170906660058b92832f2e840cacaa71739002e5518b8e801300245a2800a82ef00245a1800a82e700245a0800a82e3002459f800a82d30024598800a800f002458e800a800b001456a800682cf0014569800680070014567800680030004566800282cb0004565800282c70004564800282c30004563800282bf2aa45528ac082bb2a9c5518abe82b72a945548abc82b32a8c5538aba82af002c54f800882a32a5c005414f951a002a0a6ca8b0015052e51a800a828f28bc0054145945a002a0a0c97f001504f64be800a826325ec005412b90de001a093c86b000d048e4338006824320d4001411f9062000a08ec82f0005046e415800a822b1b7400341138d02001a088c67f000d043e33e80068217194400141098c8a001a07fc641000d03f6311800281db187400140eb8c32000a071c6170005032e00386150009031e0038613000903060038611000902fe003860f000902f6003860b000902de0018609000102a600186070001029e00186050001029600186030001028e00186010001028600185ff0001027e00485fd0015027600485fb0015026e2f68008813317ac00440978b8a002204ac5c30011024e2de8008811b10f4004408b86960012044c3490009021e1a08004810b0cf4002407d8676001203dc339000901e6189800080e30c3c000406f861a0002036c30b000101a6182800880cf05a4002406582ce0012030c1650009017e0b1800480bb0584002405b82be001202cc15d0009015e0ad800480ab05640024053823e0002020c11d000100fe0338000805b0184002402980be0012013c05d0009009602d80048047015c002402180aa001200fc053000900760028023000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8ce21e8dd8845f08bc11984171b7508ce21f8dc8845f10f46eb4223844608bc20b8db8845f10fc6e34223887a37520dbc1b7044612346c242238882364a110c24d044212346c1422188823642109c24b042612346c042138882363a0fec24903fa12346bf41fd888236320fbc1f704660714648822283ef05f465e41f583ea08bc1108213191d07d60be8cba839307f4204841b03ee07240fa844a8aef00f455545759cea39cc2ba8e73085e39d22bac1f115650d1e33982990cd60d1a2b9c58d0b46293a2b6c17b08b110d62168ab3086a23da2b4c1630cba1952200c74f080101ae0b1807300d5159e4f88532824b0594224812d02490e4e2588392862b000418d8447062915860b281810292049216cc00105b1153653c8aae8a9727e450589ee837f06fc556426582ca09922a4c027003e03ea2a3cab512862d4c4a4454585722c1c15e4543957215f458b85768517262c145453f8af62ae229ec7c1155d14ee3de8aae8a731efc55745378f762aba203c407156514d6000883882e705cc547417782ee178a069c0d3155514b647c8ab28a5323d45594153832e054a293c0010629149647b8ab28a3b252455a451992862ad228bc165024910162028ab2881b1034559451582ce1bb2285c16300d5035e06b8aaa819f033c55540d181a22aaa06ac0d51555141e0b0802a89fb251c55a434d800a0d320b5c16702d505c60b8854c836306c455641ab83562ab2031c00300c5069e0d38aac8613059435c4007800e0c2227bc941156913d63938aac89e71ca455644e78e462ab2272c177153500260048a9c89c7292c55c44e194a22ae226fca4f157113765268ab8897715d455c44b582c6195210ac4b509762b0a0ffcaad0dea27fc39341c5842a07146388c6918ce041c55541c583fe2aac6218c47038a30b40578c2e867b394c19e8e54835306a4556435d86b60d740ac44d7957229dc3c383f689a72ad44a08b7707391346674875719d5132e2288158838f1d3c0e3411584c604543a9815e899324ac4978ac4805300a40ae44c7942e27c45bc89e88897112c5eb42e385c63c52262c2e31e2507fe0ff8c5c8837106c60144098812304a01cca0b13e100b601c802d071113067778ef10a6512e629785191585090e09a824286e30dc4128836b026a11e4121c067048512a670383d11c11126669e87cf1a7d1256729891b1ca9124e1c38087071112463b181ef02be00140ae448d9af60be46bc44899c0e233c70444878f722aba066caab019e2bb40664477871e2b641c5447594ba2984559832508f511c655a826b07390f5650f83d513d111be192859f08f511b648b8913158911ae19084af08fd11a633084679556035c56c80d288cb0c942c5847a88c72abc339828c88b71bec37f815a88b30b3415c43d7859a0ae4100c21d043605620fdc6d70e8106be09c823e8337106448d8ab283331c34387815a832b113427c847a81d3058431340e38e121c0c0ad40dd955e1b3c3e487bc81b7381c1eb8e088177250455a400b832a116407481990382325c0cd820103f6002c07181af183e31dc6338c79185a310c06d8c2d18ce2ffc05d8aaa81b7301c60d80dd185a319c06d8c0e81bb30a460b8c27187a313406e8c5e83f707ec61b8c43189508066218201189a31840058c7888b305f4660419599aa334c22c8cc3032a331222cc1c11926089411b821782fa32fa0e0c21708b207fc63081c10402313a22ccc7503fe316c6298c7318d22bd463341ff8382310c62541c5833e30ca0e0c19f03f630e20cfc1ff08b2116c0e081c50896067a22dc41b180911662048c1488972f4c0288bd48883361c0038d88887f37040028dc2887b2ad46e7889b1ba110c655a8e8112d639fa213cee50a1e3b9a171c2e31e22163c78742e385c62ae220fcf3102ee3cca107cf3900123cea100c1fb187a083c20481af183107ee100841f083607ea20fc409182d106e5ff8aab0102300220bcdb51b660cca209cab502b622344a04411955e1b5c40987c088172ae41698a4a8813303c14c8c1085532abc36b881305511006366874687f727c45be89ea87f33b1425c8ec687cf23e455941158e8204543a243dd87ce0f740ae43f794962ae21fac9eb16c627ca1f9c57915710fb6128815d008a0a8a1f2cab914ea260452543e18e4a2ab21efc891156900961c78025090611ec044806102b90f6e42d890e87b3097c0ae803701b10f56447889502b50ee627d844f08f50ede223847d075f12bc258815c875b02c40598158875311942318158812f0f0456f83c4812b001404b809506990e961288388874723cc559439d928a2ad21cdc9ff14020c941c3439980fe033a1cbc25107850e564a48ab4847f08fc5728242872704cc158437d896204cc23f436f896204cc240435f85ea0d660b782768697129c57f84a0869325844b68ac4868f03ec0af800504bd0d1671588e31c590d0e441815a85c73c3c78882e314be2aca1a0c7d50fa22b1219fc74916921d1a19ec9291246057a19dc885131a27aa19cc9c313922b1219bc9851306056a19accef1a090cae47d8ab28653243c5a8890c862f0bd407d43139df205c477d431182be210447d430f92d209d2186c81f104603d2185c6f513dd0c1e7148e3c860b1bd450f887f13d905a674581691d190bce78d82f286070bd407a42ff8f86)) (q (ReplayFast.packedGroup 6 0x10b41cc4713807614340d947118eee2aba387c4a91c291c1616e857b05e61c12386c58d040e08fa381c53716ca121a2c1c07f1555002e12785830e1a335c384870300151c360fb800a8e13075c66145779d2e118474c424f991204e464541c9839215dc12747059e5e083a381c1c50381185630a8ab28cdb1a2c33684b48cc302b417a86608dff02b40bc802e8df705ec37bc52109e104ae2688cc4824704ac091890c86bf02b41af46ed94ee260452946eb82b6038c347863301d11ba6634810718cd1b9e345868f02b5190e55687530dea190a13dc15b066e1b5413d402f809600ba372c12b0246243a017c02f0a0d1b8e55c8a7909bd148e29184f08dc327fc16746df90b6270236ec50d0a1e2ab422d89ec8db70c7436cc32f0a4d1b3e045815c8d9b1d3c365874a8d931d3c36581d087a70f4c0ae46bb8e9e057a35cc7510e891ade53c8673120d1ad676782e88d6720f429a46b19a7a1f5c69f45998a1216640bb419f9886067a357c24f007a0722355ce110d5337946fd46a799d21dac67546a581a6008c06741d799d2075c675469b8c4e120a346c4a1164a1292344c9190cd2242a342cea71d711a0e3ec815e8d03190427a467f842e08da33ecce90ec633aa33dcd131a3519e609b823c8cef0bd415d467588b6195a337cd3d0fb234fa332c2e705ee189a331c203040a0562330c2cd02de0aea182c9ff06091976674875d19d5196675a82e90b7e3af4767863a8c4f12b43134113921e044c48342c585a20b1456146578d760c2207fc6d7142e07ec07f87488ca31f1c32840838106033a32ac30902b507860f081708ca70bd407846518f9a2b12327ce4b1cb9193672e8e6a8c97368c1938da486630cc429346498c9209a4485464996a219ac30c410989ce0424279464793f227f456246458c5627fc3a9864383fe19065aa83e08c7f285c0fd463d8336057231dc5c5091a0b742bd821705e608da31cca1d0011189e2558ac286bf0b341af46258f96057a311c7cb0d0d18864ff86f5142e27b230fc6ef0de6056a30ecd1b1a61186e32d84b48c3309a40af884f121d0ade15b8b050579185e55786cb0f9214f2188cab304b609a432f83108c2b09a40af88410a59184e55c82070c23164425d460f8cde12d222cc6f50e16116455642e5858a0b9413b419989fe00ec1c3414b943600220a3c98d035a0664074414182822b140a3814b13d918363fe860b8de21fda265c58b099506c655681ab15f206c2304ca2303f5181e382870102b5181650887550e89180e31480e88c031124223815888c3264455c84608bff1c1c2feca1f13d117ee1c48b21071917e63fe86fd0fed17de17f8b5b0a7116862d0858b09bd132e2d084dc889f113c265439995560b6c1cc45f5826e1434192846f166611e22f9cab30b2201dc203445f88be11740ac45f1955a143409b85ef834e2c0c0d445ed839e074c0ae45eb80fe101a2f4c3250a1a0e1a2f3c0310316141a2f2c07f1565178e55a889909ed10be4aa842f156517867158e348bbf2aac06b8ae701a1105e76484168bbb3a9475b424b9d3639dc12545db9cae399a2ecce311c91175e7188e428ba7383471045c99bc237da111cde11bf907f60fe82228b8f350c6ab45b99a8635722a0c3131a59124668b8d2c8897345c6994229845234120bec17d19c111066648ce0887f05f466d443d9992336a213c41f0896351220fc313088234ba189c313087e3462189c229087a341a114c219045233c210cc17d043233720bec21102fa332a015c00f001a0584025829100550c063ae81e709210246180809083f315040fc41f58bba16e20aac5dd02a9067e0cf8c5703ea109c6374211833e084420f8c5885c70c4c17145798af20b8a2bec3130af917162bc857c8b873b0476a45c19d863b4a2dfcec11da516f67508eb08b773a8475745b59cde10222d9ce4f1cc516c67288e608b5f393c73045ad9c5238fa2d4ce031c31169e7028e188b3b381470d4597849237b20dbcd63036d164e6b281b68b1f34e46a745899a7635422c3cd0f1a45002e0058cfc8b07002c67d419f8b06067c61a458398623122107cf29041d08de793820e844b3ca479642179e4e3cb20e0c1c119c907de0e08ce2801707040058ce6838b07dc66641c18b06085c11b8225038a070464a458383ee33422bfc1f7199d083e795820e85bb3c7416e42e39e1a0b8a2becf0b05c5131678484c48af73c1c26243139dc60c4a2bccee10625106e76f841a891b3b7420d44179db6105a218ced9082d102673e8408849b39ec12641699cf205a42188e8482d305a474842499b620922119cdaf046508be6d6822e844736a411141b79aee06da110cd730441084e6b8821283fb35b40fe444b9a56110668a843f9a0610f6676822999b208660be8cc6842331b40fa417d884e05f41148219191a31ac108417d82fa32e2213cc55083f30c462241c9978a0722127cbc30391083e127820f083e3cda107c20f1e7d093e1278427083e3cd2213c20f1e790c4e1898ef7084e3bb2189c3131e01106e20d8ef5084e3baa20dc3131dfd105e20b8ef3084e3ba220bc3131df9102620484311d1110260b48e94849b09342188e86849b05a4749424b849610c4741424b82d23a3a124c2490496105c6df424b887e3732124c43d1bb508ce1198249082e36f2124c43f1b95) (q (ReplayFast.packedGroup 6 0x1c6246ac2c91555234e0368079026e143423d48d1955602b422c48cf815e116455548cd8eee1bb2465cab511220aba464cab50d1e227a26ac53309aa27c2463cab511220752325cd6905be359a0e0c64b0382184466f41c1838233da308cce919d62c3466b417f95720954308402f82fe00ba461caab085a00ec06648c193e62d844f448bf8402114c28b48bd99e6134445dccc508822ab46798cf503ae335c21e483f907e14d245cc0af09ed1d060718740915f05a424a8e58914f0b241d682b8914b01fc11e48a384d2057c450c851121d07ee40f81fa913f2ad44b484f6913b34f41448d3e912b225c44c82d2857f0ae457882be9127017c0ae45898b1234d4693488f913227aa445c2c90edb081c16145bd957213745b684e08b7704bc2b04409881216f2117c4090b75084e109822e83ef07dc67b464b838233e22dec76d0b7909263b68eac846708cc32582491bdd20f61198dea907308cc6f44829950e2aba16fc2df15550aee41e8ab4816b1f8c05a82f505751b6600a86d8814b0294050889910711ae655c82090d711b7627c86dc8e27196c30745eb9566167c2f546db85b61c4a017c0ab005d179e22386da88b31c1c22c459989f214342878aad0dfa0fea25fc3570bcd09ee05b827a88bb117441443f99d8a3b1c1fc84be8a4b1494559442b88561662220c4270881222617c881504ed21ce287887290ab1dd442a488585f21c0e3818aae9103226444b815a90ff29d427040f381f22bc4079487b8a12140c561487994ba137a43bca7909bd149e3be84dc8a0f2ae42ea84ba87530ea4293424d9cd60932026c04d0a0d1446288817690eb2ae444c81ad09c51b6622f86d890e712ac241487195722974437c7770dc521b653c890a90d7260455c48698ea61d1a272ca6509c91a6e0bb869a90cf214407f815e8d8b06b442f46578d8a195a432c47d090604e428784e690c7081c430485f94ba217a430c2c90481217e3bb87da90bb09ec0ad445388a611540ac4859950e29e42a184451571215632d882a84f7029c051877304f502be0578aaa8aeb15d42dd484984321e4419a81d719ad03de07b8adf01f51e3e72c81698f1e39a40b44303809e0c0a35dc7530d751e0e3c2878302b5211e55a889112de13da326ce4b0c9a09322edce07165a3822125c5db04950d0e4448342908b1a543498336908714e45ab853a908314cc29089ff0dea0a7241ec15b112e13da41dc17502f2056241cca1701c627a208cc62702320eba367ce530d9d20de5578d27093234c46a348359556310c1084833864217b2418caab015a09ca417c74f0d961d22136cf1904da3c5a16ac2d5155d20b61648aaa851b2abc338878b051920ae33884b490530fa4411c319069e1b6240ec18f001a0d5c01887f4903700c41c342158206041410a825e90072ad43488802902335346938d3090072ad44b484d28e331c6455a47f582b20eb428346b18d6219bc0af44bf897e2b0a3f9caad059a06aa1c4c38b163e0e223f8c43b077d1e9613887a48bcb2aac4a885e4874b13e41d247ef88522b0a016c493005a05723f6ce5d1d9e39ac75e824d0fd31db475547e38d2a1a4c0ad47e181e22bb407947df8532241a3eec965120d1f6e53c8a5285f7013c17d47d5885e1462040c08115551f0e55684ff0f851f463be8a5d14a51f3e3c38a7714a51f0e01d81a8874b0d441d247c1864e06523dfc03701a91ef6097823c8f770c9401247b990ae14d2209cab503d6259444984128f6f0b6c11e47b5825e11ea3d8cab509ee178c3d847b3942e1b823d8c89705ad1b8644386e08f5b0b7c11e43db92ca0f6a3ccc03702b91a5e34b879901ad001e08180068f4b29d4529479982022aaa307c68b0c1d1ae653b84e283df204435c41e799d233ac0f381ef02b91e5e19284f9070d1b060d4805d0355017e11e805f04811abe18f838e8cb3065c36b84a08c77040c0828ac2827f04fc28b45b5811605722bfc8190c190bf655c858b05f911be27c846e88f312bc1908478887f1b042c6819484231ba4108424f885e10ec28e4229849e335c55586af188610fc19a812b0451130626086588af3130431d4577898215e22bac5750b69092e2bb85750495105e26084168863130421841698aea05a2213c24f0afd07f632581fc845f192c11741c9849e07242138d5c8467192c11945978c96165a0fbc24f03ed071612781c482fb0724127817c8383093c0e04541849e07242a0441f849e072420f47958392093c21f47938392093c2138d568f23093c0e482288433093c0e482188423093c0e48210833f093c0e4819e8627093c0e483131a65161e00585868b8b13042e242e389820b8a2bec4c10af9106e260841a891b130424645bd8aee16f22ddc5770b7509362ba824c881315d473884088f1f15dc74e476d8aee3a7a3b5caab020200d406b476989b6143c4f64767956a1a2c27b476182ba0ebc191847c8eb706040c281588eb305741d7832108f91d360c6818f02b114a640c87070fed14962948b6f0a4917c6556803b05b617c23a1c031019d1cc601885fa8e5f0f3c01b838c8e572acc03f859f08091ca655c878714f2138a393c2c90a891c960e4824f0432134419a472387960f34561472184a20cb41e2471d80fe02041d1471992a2146206acaab01a22b9406a4713826e1c4a1cccaab0076) (ReplayFast.packedGroup 6 0x18c2325c6f513e1171e2e381fc874b057401b83a48c730c942c584828c670c941c74631806e0e4230ac9710c7116662b48c530dd2086229ac53502b5164e41a8569985a02bc6174567907237fa2b0c7790ef6056a22fc45f0ac11596190846b15fa120a2acc15d06460a3a1e2caab02020f121eece0707ba3822297c2131a8e356a28ac6e7108d0f4e1e984e2894304b423d42138c96084a0fec64b03f90886325822088e7192c2c941b78c9606da21fc58b088a120a209ca790eee138a1e9cb6909c10ac60ac812d0c020ebc15843cb840e0b2415f43c5955600d42ef428385062ae21e1c0b7014e18dc3a043b7826a12c424043759a96204424c867a86e7167c11e42f1885e1462177c63110d10abe674876f19d50a4e55a895110fa0e52087c919021e242a06dce071c12036c1e94285947e096a063c0bf018e1852136c6310ea61d12108cab50146028434a841283f71d443aa826e835f00140af41938efa15fa0c8c05b094d03b613488a30cd609d2074c19509f20396030848280f318cc0fd402180422aba038cab511322322037c70b0dea0afc1638aac80db0f1456f83c080471dfc3c0815a804300840568aaa804315c42b588d10c960fa45598ab501da231c38c84a91bba37cc61780211a4e29e42b88cff0aca15642b58e1d04da12547208e2b1cca01b4037807100f2039444c889514a61bb44f281ad1d6a3a8c76b86710ad221541748aab1886344c1088587084e07046868d1f0b1234d40118aab06960b24257824304be119a011ccd719be0b2445e805f08ce08f468481371a3609445568cc31a622044268843d0b260cd42cb84910b5235241838d610b5e08842ba88390b7e37fc70a8e271c72392c72e824d0fd23af4767848d05c60b7433f82f3098a10c47658eb91d4e05a472c8e471c6a38947088dfb1bca084c6ad8d5310260a3432c8473075e008c1c540e5955615ac0778ab501da227c27b843b0a3210bc1f48ab3118e1c642b285590ad601b4037807100f203a402883bb07860644555872f01ca0dd41474191955609f407880f50532040c14986590a5e0642074c3e915662ad4076807100da2aac38c8519085e1cbc01085650ab201bc03c800103262aac53c803d01d20b4c52981ad051a0ebc32c4193871a094409a83b682ab1b0c3e4874f0a29054e298804f077503be17c881304f903961c380d50a1e03941dd85330a4227b2076cab50aca15c42b583e9156601b4037807100f200040c9889901de0abc4a88aab015e028434a80ed0e4e09f417c82f705ce287c3a085670cb103be3258ab5015e30b4000856b0ae2233c6938cff02a61ddc52482d30f0e225468988c901da354c5558c4318a61ba4393827d042208a466b82f9084e124466f863f117a342468d8d311a92356c109864b1c820fa455984951c3a38ac2b88cff0b0e30b45558c430422109c0e08d0d1a3e16240db8d3519be22f46848d1b1022357c1108233107a37cc6ff859d060e16bc3878e271c72392c72e8e65049a102475a88c90dd2314c32584a91be62ad42b88cff0ab215ac70e826d07d22acc24a8e411c563994036806f00e201e475188d311b60ba43f48aad198604d42df8ebd09a21e4c1288ecf03fa379c6fd8e111c4a38d47238e5902d23a9c75c8ecb08360b8c16e867f05e613142188ed70a4203ba0a9cab5015e008453c856b0002294c4c787e302a60be413e8aaa82a7000455a8a790042294c4c787e30dda15ac2b888cf015e15942ac806d00de01c403c8153032e128424e852f02aa2aac13e82e70acd064e0008ab514f200842b58571119e02bc2b2855900da01bc038807905a6294c376898f0fc62aac13e82f905ee0b9c0a981970cb212740c8caab02aa159a077c2ef01de0f120aac5210a66221c42089ed155a143c09b847a82a7000400b8011156a29e40108a53131e1f8c376856b0ae2233c05785650ab201b40378079051a06b40768aab0e4e0b243a082bf13c214cc24e84a700b6054c0aa8193032204dc286847a80432ad4010855907d22acc5208a5d000215ac2b88a4311a2234c556856500da01bc038807905e21a4c3f187ef15560b2455a8243155629e440986d1061214f409c843f035e0a1423d84af0a1e16641f689eb0872221c2b342f1956a0084057855907d22acc52080010ad615c446888d3155a1594036806f00e201e4555827d05920bc417b82e7110e25444ff86e1119627ac299809709f20dcc1e5869a85e32ad405788d104fa0be417b82e71486290417885670fdf120c23e813911ad159e25683af09561cbc1cbc4330fdd0bc6338828d05aa065c32c849d0a420ebc2b383cf006e143c1c540218ab20fa45598a4114ba15ac2b88a4311a2234c556856500da01bc0388079118e008433884b50ad22aac475825311aa04d41cb8135105a143c23984f909aa0bc450b84a6905b120c4168045075d20b61e18250872f02b441682bd08ce03941cb48d5859208f2010c3e915662ad4463855914822974000856b0ae2290c468856500da01bc038807900421c6455a842f15561cbc46a88d9027211f41d748d582b6236c09c88d70049008628c82531132056c46c813908f611f428784d5012e0eec46a80210792090c0ae48db88f60654287888e91b31b4418448d78a1e11cc27c84d5111e129c0ad86d58daa0c2238ccab5110e)))) (q (q (ReplayFast.packedGroup 6 0x11844f449af907226ba4e3c2df0bbd17de2fb8aae938719cc29c45999556310c2cc49bf9c2a16b24d9c1fd0a8226ca4dec4891bb926ce24c85c68fe71fcc55648478cde0c02358c3750d6219f449b46b19a96211c35848218ce6242a004c96715022084004443f896610fa453c663114d1ac61ba89b2844b1ac400188d6841f089410749bb910e27b24dcc90b16e2242247bc69111ed26de13887ce92b71e94349839c8cab2abc40987710ca916e62dc895b039125761108232906f02b44ae47c9907a37fa32acaaf0d961f2441b436986d20d8c06646078c0e195217fcb5105fd26d6365853c846f1b040ae4217842e08da4d9c1e7126d20de17f8b510c2d1a1e41b89288cbf197c335868689772cec25d495d859a05bc4ae49b1833e10f24d7cdff1357385446449a99c82175a4abc9571c6909062c8807f04810a4e1498ab4915f1764457429392ca0a4a4d3c04500c5268e7268e5c8ec72a043b149a182ca1f8a0fecd131a4e07f20a5ca81029525ae081810112d5267e5a6852c93372ad44b4869107390a0612882810e45266622284ce86030c0467448fd907609da45fc45d04b205623aecce90eba33aa45ec8950fb5220e3178744907f005c00988be88bf086c009845e903b220c41f45bb8892080c2dd44738022003c40e423388e608ca0dbc1b70465165e239859685bb06dc2cb422585ba089210bc2dd042d16b645e85ac919f22f471d48c9917a38e20fbc1f7119d07060e088ce84433584110486599ea2322413c0b910c9145628a8ab48dd7220437546ef91fa2ad236cc9650876013c1df41938d22064a055c0110db100ae055802a8c2b209c30a46578dde195a26ac50f09a900ce0bc8032932b00d408081d30086018a3c2c8130c7d0b5655787850ce2204c16a4991841a01cc11e498b9cba3904725479384be03d230dc6710c3507f63c981fc899b13347624989912227a24bacaaf1506204c4ba4987902626163b887f691f7351c2dc45799c82391a109ce410af107260e4821291ef25a447d40c791ee031a33cc58d0cf10f5e19a844a818320ec1eb40bd818202f24bfcab512fb2544443851c8a4b246c292497b956a25a4373839c92f301cc2294977955e2a0c339881f12eb1b5c38148bb91762322264c4c90d0d234670988d089831fa4260452788c21114293496b820a25aa41acaad059a05d441a496d8d2622024b5c44510920a3a4abcde512ad23a638388e892c309441c843a38b460e8a0d4c81f035102e62418af908f900ce05c8032929b2ad44a689610a39258e2d1858b0745257617a82c292b71264694424984923af24accddd1be612a42e949579bf625124aacab50fc61c621e1cab512a2221c28c41a98da20f0a02bc0570d190466556803b0351045e08b8118929f143c36144bf955612c410a84be9293357c1104947885e0332242c445075e121249bccf311911abe1e486ae86030c04675465b8cb624da4a2ce1111a11fce01d87f2928710f419a4941841608340ac489b91362ad249bc7750cd924d61e4834c899b133476345798b7e392c2bc4933866a347226bc3350921131626b8ab8886310c4179c4c505e524c66f38dfa925f38444688e34925b235c423c0050d611fb668e88468af31fb42bc47058fd23c1438248479a4e20dc69888469257391c3c749299ab6084a491c3351a3a34c2382cebd1d9e1234382491d9572260453b889507ed241628789f08d571aac46849038b1a04dc286845308f5133e28688a2899b1334267815c897f03545558035075d08ae113822b08f5012602480ab097d233652e88cc805700c401548ff8fc6146247ec96511220e523dac58d0f6923ee4a88887129523e65328a63158923de5a6831091eb260453a87d08ba717242e9430f8ee61dd40ad40bd817a09a4334830e91e72aac23b84670112097a293cab914ba149a426cb570e891ae610386b9155d1ace42686b291df04e427943098da20c2246dc30711b504560e3815f0c5e0452474c8130fed238e40688210c8d236e2d7857491b3335c46c46ab9be6377425486aa91b31e5419a812b0ad11d8e4bb80088ebb1d743b1815e91af34f43a08d3e91ab04dc38748d38ce62a0c483457b8af60bca424c5810b0a2b0a3b7c5a308f51c3e2d1847a8ad31c3c2b48848845315a438782288e4b1c3c2b4872489831dbc26045798ede15e22e9ce1d0ba507262b4870f039116b670e85ac860f3874183417d8ad205f22a0c5690e1e150220fc5690e1e107a3cac5690f291e4e2b4870f0f251e462b4870f0f2108662b48218833f15a40cf43358e1e0cd2189c70f0ad20c4a2c3c70f0b0d002e387800b1a1e349216ec76f05b90bce3b782f291a3387471248cf8e1e3432464c70f1a1122f670e8e26890b04dc2c684848c4b1f243124033806600aa28bc12d0a2d228e09b858d08f51c163b7857d0e0921a62308522908f35246898490908318dc50f87448b7316e41094835955a00ec41a44d79302135a41acaad025a06a628681a8905b04bc1b9481b8116019c0ae4811902a1dc42fc47ef8c56057a3c0c50d07091dfe09b83728bb7176c6f9476f9e2e20a478c47519a6e2042265c58b1572168c2658b8109bd1d06144815c8e1f33fc1048d008d87120c57e847e8d37009c0ae467f8fd23af233dc42d103519664ff830a898f1c1c2634631885a) (q (ReplayFast.packedGroup 6 0x27ce4c1889713e529b622d833713e112d604084b494d7260450b89f085a327ac3b381ac805300a42fd417785a205da185c50d0a1e0c2c5564a67943e09b2340caad0dea1aec3404a65867a000c31e484f84d2213c51445178436145a531c15f0c4a1f5c103824094c301fc49342fd9572080417e4393872602e252fc5a30b1621a2528c1ad15711db652880af02f6297c17a876c94bf2abc55c8729131e26343f18ab494a32ad434a86930baa2ae455781ad0e51293e55c820107e5293644d887d09fe00ec24941d18eae0742191c32303361012390c72102b9292e50b81c69457143c27c89fa944f113c3dd44bb841212ea4d4ca7510fe2da427146098592198c160456f85f20bd4304416982d226a472d44bb8ade138a1f9cab909760fca508c445017305741d780b8940f065c243476d858e1db246cca83155d22d62c988d88e4b1c942b48aac90870edc5908a0690431e1c47447938a661484460466f8cde2aba0fbc1f719d207040e28cc519862c2c67544219566246c21041f3955a1d5c0f945b7955e2ae453c85b68c070d0c301441f883e0722051c0a314210db61b68ab28ceb029c33a47918f222082026c01100991b5605186d4841b1e4451540a981521e4a03bc20d00ed192e50f864a82771ff4513400f801e04ea380c843155d0c561a7831484cb1c0413242ff955e0bfc29e47d9887622d23a0c7d90e811d8e412876288bf003c22f463d8c7a394a3dcc7b9117521fe43f8ab8948b006c0f34a43803a079a51fc50f13f5130675184c0947b00f406745ef8bde2ab2363c6c715651c76193871c8ae715cc55c416782ce0cf251dc53313e1236646c851e947329d448740b9864602e231ece550c7928de35d84f48bd72acc19285ea8d8f0c642034117822e0eba33ac6c70ce9078e0e981e2863b0c7423e4a33930228ca504cab50d2225bc05d4989942a21144c449fb93f627b20a9c531009e28240a947f3955a13fc3f943a987520562319c4f90c650c561978314946b2abc32887710bed28ce50a88911181250e49b84d11175147e66b8aad198613444a1419183221272289c5130a3e18ea07dc0fb01ea0a6421d8a79120d22961648591040e2292402ce551ca62014403891e924f081c2c8805e812f025c484491f923e249c562466d8f1619b203ec25f042a01f24e7c9cf079211da370ca1713021b82518c4951c5907560ea815c84cb1e341324a2f82ba0c8414745dd806e018a20bc5dd082d28b6555803702020342515c821125128a64b283288fbf1f7c07d4a2785be160c11e427992d209e2512caab085a00c40664a2182ba0944196806c805f0d740174a1989f61282508c6d30c0d0ee609b83b894132c9c1de4a05853a27ee5bf89ea86b30b341ac47738ee60c22026c75b0099279e68d8aaf1a6e0dd247ec2cd11f925f64be8ab48c07056c3738602930b0c9420748218b26109c66f89370fd916e614c890a883f107c2dc46c180e60732285cc530dd21e5203bc00d04aa01dc285461392d220820f3c1e709a22ab22b9c78709c506c60d886c10d350bb6102872683c7078c1f0410d875e189c02182ed021a03d22a6cab90baa184a253cc431556314c37481fc8393164c2138cdf126e10f419a87ed1a26072469342fb89fe1bea0f6c333093901ee1a8807a83ab0ebc03ec32d094d01ee2218a0909f22abc4c28ab90a9a281417a804f156a01ec03e81ed085e2aac1c7839f0fc20a6455a8a7903aa25944fd407d9556261455c8aaf0f0e153450282f500f629e42b98a0700fa10ec17d89e6941328141e1407d809e14ac056807c940f04d4258847c940b261455a8aaf0d2a2ae434981ad0e511ede1d786c28f6301cc06b454d930a2ad43488ab912d2227c2a682fb95721ec44f283f6839b04dc3db407d81ea01f412f405b825e056202ac05b08fa017402a81cc81cb039423d407d80fa0bea02dc06500b6073236ac2710da926162ea852b089a061c4c24a03877e01f603e83ba916b0ccc45a83ba940304d4128498589f213c240ac81513092046348881093f722cc48349ef860e16ba4f3c43b01750a061e483cf05010a1e09c84f4805f00bc0ac4281850e0a0204bc333012d2776404846c914304e445049d387020e0c066494b8ea613d243cc32d02b921de19984a680f70d4403d486d8c4e128a434cab90f0e21da41fcab90efa21e20ecc1d915850ad6030823a80f72aac43482b500f6274c5578ab508762ae453c878709c620fc4c6898f129501ee4e98ab9155e29e43c38ab509be2c84436804f0b46138c230852b076e0bd403d494b8fc602ea434c9d315722abc53c878709c62c840c3886890db2ae45578a790f0e137c34889690ce621b446f883f12950326064805e907f2794394413b825204ec41f499f82ba094402383c690ab1a4c42a48a189e61d5c0e6436d862209a44cf418b94ea22820c1c18b03050dae1b5836d01a9130e1bd837f01a90a1e143815c82e3130c0b841db83b605c24edc143039914ee29b853b16d62aba4eac20d00d52146339826910a22a0c48849d3889a0d442ea852b030e2c8427847b98882134449b479384e21ee203dc07b0f25222e2ea80ad1115021e09a823f00ce120203dc07b010e0f1a4e8c14309621a324e7c07b010e01b20c1c18302b1222e0c382f5111527366a382208e831f5c0d787409393) (ReplayFast.packedGroup 6 0x3a66938aaf0016163c2c484991a26347a054c01d003620a454181d48147052409240879d4616c42ba864d098101de14c88291371014e0098076805f2aac0178691156900c6087852c805f00bc043844d0baa152c53a8aaf05aa0aa43c386d7102619ac2088ab50d2a26dc0a780a9014603a4378844d0baa285c192831b1566014c52c8031122a1d240fd818a81d32ab427d86fa814700bc55a8aaf05aa021c34a89b70b4609c43c380e9016e028c09c819481d31a543f185350d262202054c69511360d7405489a080631aec378807b142e1d22017cab501d200c4349869504e20c9c043844d02761a4c34a8271010e00bc05b878d01460dac09c87c0805f021c2a580f90e0e29d437286930d2a09c405787e30686000442b881d005e044c55686bb13fe04741ca413b9472215c3f182d701460dac09c847b09f61ecc556411d955a0c9c21788a908ea0f8207cca750dca1a4c34a8271064e021c226854b02ca005c3f1834310ae20740898ab30b1603e455686f10d76082c3da812f0a0204ec1f088a9072903e650c802e81d324fc01886930d2a09c445589f480a70d440c1852a80631a4c34a8271064e021c22685d50a9629d405784f906a211dc1e48031087617dc1b58583032a03a409c825f023a000442b8909053203e402583a102b2014c278411d84ca1f8a018c11d064e021c1a884f90a9610bc49d838700620ea446e8ab30b16122a1d4ca390666215c3f1816507510476193808706a213e423b83c9079e1a54349854b0c0e160c16b811d0729181e349869504e20c9c2268a3910ae0b5c1b580e902b917de3c38aae8b0709c43d2836b11ca2acc216848a8753056401083a889172acc3cb44759566162c16f87fd0b060c8c20386a50ae2224a07ac0f508761f7a20bc4550f690dae2d18a908193097c06280c881fb0c9433d4087930229d40578a7f142e1c1c07e820713e22ad428786931312220449f893d0f1a09942fb81390b46105c19984450b46226c23a847b0902021c190825f06d601b424545f792b62ad220bc6d3142e270422284168a972ad45518ab314ea058c34a82710fa22abc3c387cf0b462a3c5568a950c0e2a540b1869504e22a8c5598aaf0f9e168c53a87d1151e2ab452c8a550f0e0054006894100e61a4405788df0876013c03d854b1012194c14c88610fa617da46fca9502c61a541388aa315662abc3e785a314ea1f445478aad14b229543c38015001a2504039807b1182284c5058a35072a202446f8a3910c226b43e982fe8c0f204c15486f10dae264433581390c0e1acc35d8a170e912a565518ab314ea1a54557816304e21f3c2d187d10f0e264409c8a9493230b244c84aa3801a004c12a80af15462752547c015001a2504360403993f200e22a5c6fd0a9627a45098a35956a09ac13783948adf202451a423f80ce08fa20bc4b309010bce20b82f2863f18d42b78aab015a2a3a11bcaad063e13fc11b4abb807a00ec27347f98ce625a448343198ee21fe418c48d1957206b4141437380fe0dca2e4c15b0d7e0c22288c94511a2176c2e442e188660b8428845918b222aca55bca45055e24b22f5cab3085a17aa558c4b104a12aa618d847a88c72abc40f86d108c5240e00a831b12052a9e0e08593084d1d0e555807f085a0b243a142ef86a2061c295426d84da2d5c1774aa5864a13e422180e5051e09443184aa385320aa247fcab5131e26344f288fe8faf1f5c5574aa19be612a42d44a9f864205722c8c42d0b2101ae331806a938729e44e14a9d82de0a5235cc9810d71080610085d50ad92a6e66b84d102992a664f3894893bb2abc17f881713b9052e3288a11029522d645a849093eb1c1c50b89f489b3226c28784d907e914d642b853482cf059c31e422998a62aac37482288fbb216c3ee45f395660fac2f945a78b1a111429f459d8b3a169c2ed8dfe952f164c21e476f8ede14b2482c3270a591dbe193876e82a3285c3838904829b337c49b413d82a204f40a68ac4952b225c05188809527220419b8a7e88931124094460b9026182a1abc3570cf5284640b86508927007400d858b142100a606884930051131e4c084c6952329d45294a8f85920af20d8c0d103612a3650f889113d92a2e4b28853120d04fe1a8813e951334d46a541558d960552543c0ad15552a164b28648863320243fb419981620eb4133831903312a0655a842f073926a64d48ab88f8b19cc4b481268c4b057c312866b0f891b1e128832d07811646559807f0b221b1a06dcdf301b616a22ffc8910bfd04665568137023129fe3838a1713d129f60568aaa923327fc48c413f89f21bda094c129027d28fe0ee8ac28c670c941c78633147d289e28784f913e113762d1858b09b917a6216803b0bd114ae27c852b09e121fe4148a790a7d187e55c898110fd12f60f88386896f2ad44488a08842b085425b84bd0c750c2630f83088f2f1e5c27c8031144d29ee217854687730c6c1dc453d803a0d44128832d0a4201b2088c53d0222121a539c4450c4e12023f7c1610cc51d1e3a9862d0e8d18be317875304c51a0655687ef0d0129c655a895112f5197e31282690cbe057a48cc88713e51a6e17c82f501fd0196032869a922319ac48c891094db1ff442288e8809b02cc018804c93e71bf44fd42798ce62a0c13c445b93e6116c536889913f5))) (q (ReplayFast.packedGroup 6 0x13c60b989251242057a273ca9709ad132655a896509ed130669384d689772abc4098486896f288c42d88c489230c8449a448b89022c8423e44758c7203942da44519a6227320cfc19f126e219430889b08897082c66f8865153633144d84441866a24cc2688cc4816b161c05a42a986d60dd42c481cf055105f6105817c887b385c46444279c2e233a20fce170b59104670a88ce87c320f42ce43d3907a38021dcc8390b390ea641c8e008443352411043a19a9224a21cdcd351a9907de0fb8d1e870f07dc690400b83ee002a0e0c1c11a3d0dd60e08d2086d70704005435d8e4a112a1a1c72509210cd63928d1c8647164c22043138b26109a0cfc19f088103e601180f886170d4455243018ee229b216ec32315650a0e3c8841e812f26e404b42718de2202c3fd87f6825311440c681288473169c55c423788aa145a116c0cb109d01361a9804c845313e4185416d816e19d2051c16d0145062e1e98ab883070044481414f88c212ea007c181001d04ee3ba861a823b012455c811d027605bc0a789988277310c2c984270382330c3dc818b0276060c3b88aae8277314c3748725027625743f64183955a20643068691156904760c1811d14fa044c6ee8ab507322acc44389510a31060e2c984270382335c66f894303162ad43488229027625743f6411d8b26109c0e08cd719be250c0c5851f027625743f6410f8c5622c4456836c81d3314c3748312816b16241414027804e08dc4b04049816a09c402481131bba04744ff898d131e1bd455a829d05ba354c5578d27045a043c66b81f701d206dc4a481831536164c213410f99862abc3bb89ff0dea1cf439d873706be0a3417f86e3021e1e6c3cf86290e5902d613881131bba04744c6898f06c20d9c1b18ab505ba354c11c8461015a0b341be8137024a02d423d4239998608b60e281c1155e349c07481b71292060c2c987b8816b08e41ec404980922ad413880b50d2a1a4c0d640b5823a01243fe877d0c162aba024c30100920bd405a8b090b26109c0e080ad1aa603a40db8949155e349c0c187b919860b243048a9d045a0ee2180c11d0b26109c66b81f70602335c0fb8ab5023a064c629819f084e2a6c0c582290276257455a819318a6067c2138a9b0fd90c066a980e9036e252454d8d21039d02d655a8271023a0c0405a8cc3066a044c6ee811d04e20c0405a86f10efa1ff44c7898d13fe1f8c30687330e7a0f844dd88b111fd0cd616a85930f7102d633087110ffa05bc166898f131a02d43058aae860309c408e898f131a0b7416a8a9b0b26109a16ec77d0ffa1f8c3058aae85ab2a9c6a9818b1a4206dc4a481ce855325240db4283953206da138c1131bba047413886f1156a09941a8828310be2aba141cab30b3e2a92132c9ff04c909c62c98271155e1ddc6938d53059204740568427038203a40db894903061ee454d8cc3052a0d7c1168283156617d2138c11d0226377407585930552109c0e08d5302f6061c074851f153609c40db42a993fe099455a427182762522132c88713d506863d584e6823b04742c988ba824b1184235411d823a354c66281c50382062c69081b71292073a08ec1131bba200c66281c50382314c0cf88bb03162ab408e816f045204ec11982210fd9047655682cd0231044e089811d024a0b742cb8d53198a07140e08593117604ec2f884b70451049608e8cc5038a07040c585931175047608e81c10b26109a08ec113001604745578d1301d20b742cb8d531a4e04940c1411d9a3e162416e859713ce2ad46a98aaf023a2abc1388265033e109c0d042719aa62ad437e8593084e1ee454d8cc3151a11140b7850f1146053a08ecab905522ad4164811d156a314c348896f1502164c21387b91536330c0bd8a09149a17b436d411d833e109c3dc89431536330c0c3803b09fe1db4621811d12de2a045048a4d026e09c2154c5930dfa1e1c3dc8cc30bfe2a344c6898f0e3e1f8c47442718bda06ca132cab51122354c629869112de13da105c19f084d04962c987fd084e250c0928ab48277348468e875082272ad45578113038a0704005813b1a26347c2c4859713ce164c3dc41cf955e349c24c8a888343222c66b8a9b19be2ab43588d271a69048e5598123122a14b209dc1a1155a04ec3748113038a07044088c53033e1ee40c58d210b2e1d4468e8c430e49070e3b880a70df21afc36a41a18dd204ec53e8113038a07042c987b9031634842cb87511a3a1c1c62183990ad22acc62986911022205418c879d0ffe1e9c2f88cd7087a0cd46748ceb14860c040f3876504a2199c0d089710d3a13220d0c0bb1136221c2868195864211da09dc113038a07046a982dd0316164c3dc4113822604ec0ca8ab51136164c21389431886047434889690175065655781950316165c0c18d26827706846a982dd01d1044e6628593084e0704005811302762a6c69085890b2e2abc4f387511a26347455a8771198a1ff44748691045106860e08593084d06560e08593084d062e0058d210b1104ee661816f14fa04ea0c1cd211a6a0dd20a7c8330db504ee661839915661b6c55a8cc51986070c0e781a10bda09444e786d912f904963b888e918861a4408ecc530dd205f2089c593084e07046a982dd01d1043e55c8cc3007633140d688d101f22acc44b842d07360fd207cc1ad0b91) (q (ReplayFast.packedGroup 6 0x314c10582d915662ad40078aaf071a1e44661819f06ea073c3be85990952013c52f8a791dae0bd453e80491bba0a7c1598211085637cc2d48e41074e15cc4c6898f0fc6010c2878e6508aa04042548aaf0dfa3b5c19287fd020e0ebc2458827027200f40848167010e159c213893314861a9c0f381af068e0cb4248841904ae188a021ce4118a6082c1ba81cf0952013c557838d14be0c9424180e5095612bc12f861b087239940f38933084e159c04386cf008609442ee40558f1a16cc298804f0dfa0bd4559832508ba0154287846508be052445040558a62013c17a8055155e29f45598483095612bc256825f0c3603dc21d8439086e0a6414782c50b06049c0018a628b6715cc4c6898f0fc61ec2232c04d1566095437d44558c3610ec27b861103b90e9e0c0804d1566117412a84070eb50e3623084450e51084655a8891001e2acc0c281810bd629e412a85730eea08440d642d9871a27fc55a800f155e29e43c687fd0caa208434a86930eda03e40d6868110960b621c6c00f0efa2ad437e89ff04ca26ec19d898f0fc61cf42fc42138b661ad4246831f0de6083a0efc7090299076618f820e80871b9400181d8801f2ae44458ab5001e1a444b484f71132225c2b0857e801f2abc5598ab500862464192842d0dfa2ae42c587fd0ee209ec2f583eb07d2077c28789fb1136077439780810b4e101422a800f0425077e559842d0b16077c3dd8465025e0a42109c25102ba0e34045803d104d078e01b83cf0709077e192845508a60a4433d41dd92da20ac44040438bd61bf476b8e6515661ff453e81dd156a1bf44ff89bb110e013c557877114fa2ae42228043049e0c0c32981010532172441484ba80872ad444389ff0ffa29f45598ab9088a1bf42c587dd008507763c88cc30b322ae42228ab307d610b419281dd0f2237742c587d31be638b408e84a90b520c1c629820b1986067c1ba81cf15660c9455c8e41088a0ba475a858b1d4617241d7828f0aba16942d5848b0a06142428781390c760424279830302ce10dc2d7887b0aea077c1098ce9135624cc0f141dd809e14c41e780370e5e0404031838505220c0c0ee8509029210e421b83a710d9078e21385668087013c1928043079e00dc08080630606078c21d87de808714c455a85c9051e20a41bb83670db2010a3efc8b10a391f7637e87fd14fa2acc55c86ef088a162c19288b1104e12bc25883af04be00dc06a47d38fa61cbc08083ab06051f4e22285c9075e0a3c2d285ab104e140c284803d0c760c0c1d5839f071905f60cf870902f91f4650e891e8087013c28e804311620ccc4138ab10781010e28e890711620a6441383af0202010c18b47cf875e209a382c5c10e091bce17185c58b820ba220ecea70b6507667298e550c7a107420a81d88b831fa42e045b38fd23afa2c7ce4d1cbd162672585b28b0f161c2c7436b86d61622005c00b0b1115f62c385888af73c0c2e245359e0615ea282cf050b891146782857c863f3c142bd413189ee04c428c421b8de60c7a0abc15704350c2629a815a816f223422840a7814e02dc184413f888604fa0b8c50502e10d7619a835c846f05d411b422d817e08b2026c00d00990cd6191833489e323e42784047807612c42578117008d1f0e080804301e91c460018a2e848f04d4123405381c2014a2e4c5310e210e0e1c180d482fb05f449b421590aa220203ec2150a6201f40a1868c8adf0c1c2d843918a1a0e4225dc73b097511464b288531189086e2b78aae8147086c0514427955e349c24c845086af0c941ab42af9886142a0d7c6a7055e06ba208c4110b92109a3e0c3cf13291ee637e89fd13f51ed62c687a7145d011e128804702b91ece55a889112991ec6383898680a7014c0ac47ab8b1a210a3d3c58d076d1e960b188808f3f34fc3eb8d3c87bb00741ee479d80320f723cdc9ab137a10f20d7c1af03cd1e5e22e85a68f2300ec21683250bd22c9c3c0478d955e1dc433587cb0b051e1e54186710fb9084e78282128eeb2ad434984c88e73144471a450199be1402399caaf09322732043c83f1c5a0c1c781883f010e1cb671689aa8e4b251421345e78dfa27fc4f6435b86b6179a388c9d103a91bee2d38407956610b403a84068df31f2434e443d9bca10f2372ce531caa059c20e8415147d0f5e49983d6887b0f4c21e46d5941a27e44f646d3895226ba250c4550941103655983250b161032203cab3064a162c20346b7902e202447c46b188c21c2c27689e88ad30ebc2b4469d895226aa33bcd130a2d190e31586428ceb16ac2d28ac287230c941c84667876e15620e9c89b085e1462023c1d3008e018a330c1cf1a26279a30dca7d06050ea66f283a88c230204233460d92e61ada305c21d0e99148e0c385228447379c111449f85f2181a15ac49f1676128a033c06705690796056867682e307940b8460785822c2415e45f786462a6c662444b99ae112a21ec9ab087a17262ed8dfa8b6b38ac4768e2c8b5b2ad4348889e8b4f01340ac459d928a23ec3544195879206521c5c3c906420e2a2cbc1f10a8d164e55582c90f61160e29c87390a7515a622186c286470c8c49b88650c222a5a2a5c36f145d14ae34481148a3f00dc2fd451787ae0e842604501926e1c240cf449b89ae1c241a1405d8fe601743e143bb89360eea27dc2691211) (ReplayFast.packedGroup 6 0x20a44e8804f00fa172412880370376018a02ac117001e00e455a814b0baa060403a8e2b1aa6062432d80e1095225a424a8e4112fa3774089831319860c8c1ba81cf12920ee418385af1cca3b5c05d88911be6159c4d5864f049a102402a40bb955a184c489831319860c8c1ba81cf129225a44be8ddd092a19cc7328ed71c8202ec28e868f12a63a8c2ba8055049a193c4d585671be6043454586d5061e19443804075809a162c21683250f2e095403a8859081e246c30941498ce61fe43818333032e0ad208bc0ad02e620a41d3814b0b9617440e182971566111429881930292129408b85df006e17220e1c00f02962c5c16482c083272acc22e846482e7003c0a583a705ca2ad401c86130ff20ccc55984450b961744298845d085a11940a4849d056a157431384150819055e1538df28297081c056800f0e4d04ee562846d14de184a086ca1b0ec5041e03881ac81ef2ad434584c881c301c43624039801e0bd40568039059209da01cc039155d021e4a9880709c9014e4ff8887140900e60438a83001e0d7c556827b029606140c08ab5020e03dc4ff850f0072226c4408163027619c42d38453127e0c6c48384770662155407282508073003c1af8cc30dd2314c6a980390d0e310c19a4039801e0d7c55680f71d46052c7328107092a39042548d5318a6082c661819f05520dd40e7894913fe37741dc81890a1e00e40a580871506175417a80ad10b628543e189c90f6900e66f98567137e16bc2ba8087119a2a0c0c281810baa3b5c0568de50d561044327824d00723a9c3c78e471c6a38ac21682550b160c94029840f12360384080844508e9014e21680750522114c02940f7801e354c629820b06be330c0cf8375039e2524154814b156a021c08388cd15062ab413d84a9030a06040c48e650baa3b5c24a8e410dd227ec086889b110e22046f98aa11bba058c09d86710ace169c621893f137e0cd448385af0d0e379435584110c9e09342048ea30072114c18d80f71d4d052e00782f5015a09f2086c787142a116a084ca5d1302008c54840f78f1e0cc472382550bc1038617a830301ee10ec2dc40878952041c00780ad156a125472082f5059209dc0c0827d0b9617444458ed71cca314c105835f1986067c1ba8d53088a163455781cf0552252475180870b1a11144218ab50b9617441648109015a2594448851d029607c41818a2d020601f40b98a2e810f37cc550810d0876052c070897d1136226407b81571bba159c4df85af0aea021c0b1803f0d8a150a043c7970b4e38ac18a89ab0ad6021a0b9c5030ce9055e2c685cb0ba2081c1648531009e0bd405688290aba03d418a83330eb60f040398281048e0942070c4450b96174405680e100fa157418a89d50eb5052e22282c9015a093c51685c90aba0c543ad89d501c209fa086c4450a620424056830302a60434080810300fa0cb433a815d079a140c0ed413d90b625944884109815a10dc0828302820f2acc00782f5015a17ac1f483eb0eb60b2413b40399d46084a007c039001e01ea01ccab5001e00e44b486910176226c4cd81f111ee041c01c8ab512d21a4405d8897113215842bf4107955a143401d82cd0bde04cc53e8028810f193402acea31d6a0ba438240438b16261201cc00f007221c45574039801e00e455a8aaf008601542f840438072013c021843b010e0bd43f04043801e2ad455780430be1021e01c829912e900e601c800f0a4e1f042e480770aa2153c41b40778a1a152a02ac899112e215442e404381761a4c13d804280a7162c3dd40398072013c5568ab5001e2abc3b88855150609ec53e82150f7227cc4fc80430876257c4b386530ca20a6429d853902ae1adc137846d02e626744cb88c0808702ec1ca8695108a1f8c184885711ba0ca201cc00f0a4e29f401c843b0606040408181050b9216942d5887b0f6900e655a8aad0ffa2abc01c8043095237cc08e85a91bba399472086fd14fa003c42a8c530416330c0cf8375039e149c1748eb50dd23b5c24a8ea300a6226c10a889902ca1afc3628c43066a109c2b389bf0b5e15d42df8505041e0c7c2468ecf0cfe093432789ab1c56162c21687bb0a1e2aec02682c9117d014e2548df3023a16a46ee8e651c82003c55a8aaf10aa314c105819f06ea073c1748eb50dd23b5c24a8ea301760e54621869503e20cd436284270ace26fc2d785750b7e1414107831f091a3b3c33f824d0c9e26ac715834508ba0ca41998153009a16ec029883080872ad453e800f0a4e013c4be843b0606194c08082990b9220a45578771155a1bf44ff84bb137500e655a8aad0a622abc3b886fd14fa003c293896511221b5401c8439086e093c1cf83b507560a4c3d986ef0bf6254c01b814b0b920ebc2d284a3032e050c17f89dd02ba0be403b819501ee040c43d40398dfa2ad444886d512ca2abc3b88a7d0a62003c293804f0606194c08082990b920ebc414890712160ccc45b8913094627b40cb8a0713fa28444ee402f8bda276c0ae400f8be2003c55a8193001e1df455982d90086132c017844306a213e4559842d0f7500be557800f0086070c55a877d0dfa26041f286ed007200bc52d8a570bf20c6440b826f0bc60aec1ce8671027a09d2021c04315662abc52f830a80872acc16c800f0efa2ad43fe8aaf14f2297c1c6879100aa))))) (q (q (q (ReplayFast.packedGroup 6 0x14aa051c00f03761bd455a80ad12ca2acc0d98ab90baa028c2c6827d10fe0be4364864881470d4427c8195001e06ec50f8ab5010e002437a85d5043a064455a8965001e2a0c05186d705d608b430c83db053e0dd20c8c521071a0cbc18d831508ee158c1e7819102b906ce55a88871572146c5598a8708ae05ba096c237025a065c0d987570e91148e05685d5040e15b217ecab9089a175417e86f68a372ad44a8851d09ca10ec55c844d09f20d442c683b70a2f14f41f64511955a18ac3a9864108a114162b785750b7e109c107831f086219fc1268e410c9d14064d883a089fb1044497834508f50e4e080839289cf13946f9445188a22ab2095c0b919ae1e5409544e5956a259443e89510a3905be55c85d505921534103816e89971a540d6435f98a6112c66b850b02570d7c0958922893f185c164849e89931d4c3a3862d10991146315894a862325441884401903e1b221a4c6f5142e114206ecaaf0d96287c55a888712a21bd432c815508020bac4c189cb138a264c31a834910ba0c3c27e810b01b9031e33e80c70eb9115675184a905d21152260c65b00f20cda1adc64315590bae40682ea82df05bc15c42fd9572063c0c6825506b60bf225ec44b19ae2ab466184d11362248a25dccd719862ab42688aaf1a4e310c4d944ab892a268a24ec4b109660554532449b925e125e1ee85c6891b14bc55b83a080df01bc07f400b83ee002a242c3870015015602a8386888311041c343a187ae13041d043dd87ba1e7446b4257942e095a0dec1bd1c8d117e3278345092a117a01cc685049a09242ba80388907193c23d443f8dae285c541843f0dbd107622e8a4e83b3170420e81d888eb16fc126847488f715d4126825a88eb19fc0ecc42708620c7c1074117883a17141748116817f1c9420981d90aea38b42df8495017d10361118738857f1254206425b8cfe170408b41a384b62aca0cec19d03460afa12dc25b04d21dba22dc41d0b8a109c22d820e88c73a8c2314117883e10c408b44658d7a1dca231c41d0b8a109c10b845b863e10c4174445188022d240e340cb8ace1aa43928413019615d471685bf092a11420b4c24d02d219fc34280399d9600e2065c92f08220d1406540398b8600e422d41d98e4a24bc208834503b1117e716892e812b0cb404a445b88561054107441b9d96106a208ce410821032e2ba85bf019511564d5845483b315d412681d8817f193c213824d017e083a09ecd13027a08620ecc67f0b8210dc21881d888ab16fc228c64f0197109c1268217017f19fc218831e817702fc06580ba80ab0c4c02a80b88883112c105850080733b4401c441b9da2106a21bcecf08a10b8e76782e288633b3c01c43d39bce0f4a215ced70861109e76b8504883f3b5c2bd44159dae15da209c9bf0b11104620f8588860f0c1c2c4440f937e16ba206c41f0b610cd619a875087cb24cc3a843e38a2238da1e0c9451c6d0e9651e8aaa827b0f0409e43478ee20d1a0ebc3c103ad05260a48ab4856b0ad41d243a78baa0e9a037c70700dd0f3624d88b481d303a462986e90669021e4fe8086878305f422043bb8066143425081588013287400443b5864a162c28684a1006609521d3c45705f5078628d83e303c10e7e27c82670a450e561908484871f09441c8438d8e9a04fa1c2c43b0545007655c8a5d0eee00721bac26d02aa057a0bec17d01710bee1a882fa83af19dc0eb821882e72ae40d6817286bf0cd4698435d8f1e28c40b44359955e19ac3e58700868f2a0c36b88130c4905a62ec8168868b15e42c743318fae1a0a121c58d0486133a194c50d0ac90c664e18aae82db1e240b64309955e056c3c186d105fd0786255850303c10bbe197834f07810b96363815c85b329e4309427784ee2aba165c4f90ad1054e0a98878858b225443a42199a26330c1918d1b155a0d7410c8d130a2e14bc0d7c66f035d0b061638a9c8577175415d4243953e04d4121848a8577113417742b589f20d4419083c9071d014e37a805281e30ec41d580f0853f27142364297892e0eea14acdf30acd09de3c4846284af038c03c424786f60e0423d41c399ae070a10ac1d30709084e10286630c022aa2108c59f0be9077e38389f7141e26ea0edcd130172346c66b8aad198a2a5c09e41cb898208820e1caad1986134427341bd8b3a38d20ddca1f0dea09b20c9ca230dae0b2a0b7c3e907d61d3209ecd271a622abc29788470a2d02e618985f6805f104c55c401d957229e426f400f801e2abc438813d156614c40078ab9155e1ddc166816f14f205cc23080ad0b420bd402783c5005e007405c418b94ba1ddc53b8a52827b04f4230800f02e62aba0bbc3cf0c6105ce55c8a79031504f60078aad155e21c455986f515722abc3bb8a790b4204f4192842d015a0b2403f87a90d4a072c3e7414b957226044d441498dce227a09ec86f1571045e29a820e821b16140bb40e190ae244205dc96910a1028e541813c80fb03543cc4075815a0a5202ac1df064500e676b848c801f00e44bb800e808f203c4128ac4801f2abc01c8ab512d2045c4be8055014600ec2868075001e052c01c8ab500aa0b340b784450b96174429883591112011c0a48829094a06f436d4075815e02c41d6839d05220c6c25e4055815a003c0a58055162e0b2414a4055829611142e585d100aa) (q (ReplayFast.packedGroup 6 0x25240db81bb12ca390405686e91c5a3a8c732878705d204ec05f83370c6a310c0c984b707a2080422288910dea02b42c58325085a17440298a8d145618cc43983b1075625ac1864201841a08041f088da8403349c50f8ab5112213446a98ab91cca26cc1e9879b0c9e09340ec878f1c8e10346ee8659066e081c10d41fb9d6a0ba409d8d2719ae112c24284d10882330c4d883e5129206dc7208e2d0932399425e852f07c227bc2ba85bf084e083c18f84310cfe0934327879b07a6310c4d940bf943e0c9405f41bf8b160c94216803b0a1a12841da8445080e0394148838e8277111437a849d067a059c31c80370202143c4e381be817f08a421f40bb9d4612640518d531cca2ad40078cd703f62ab466184d1038a05341c38485152e0f944a481b7040225a405d82e91d6a390409d8df3154212a44be8ddd0ace02fc354852f1246349a09dc81f0012021c37a8a1f0c6e2104136822d080207bc30286bb0cbe1ab409d42019aa6003c66b81fb1986071455684d1029a12141c380a3152e0f944a481b701b22ae42548237001e354c05181fb155a330c62986e90952335c0e284d1029a12141c38a9707ca25240db8495156a002404386f51d46399450b86d7150607441758c431bba08341dc83a91c82103c2ba82011be61aa4392864f049a116c3c78e470782174c4d98d26846f3ad410b8df31542310c72082e90dd2314c26881c5029a0e1c54b83e512923a8c732820d0f9202fc49889b31a4d085e22286f50b160c942168ab509ca2a3428781e3051d080644886d508da0f6a0fdc0d9157200ec16680ad0a1a162c22283930bbd0746443862081b3036455741a3888a0dbc1be832712c5056e4ff835b02290386222884281b30364556803b059a2acc55a80e102b633a46758a430cba19f43af8765001225a4134861314de09ac1ce80af0ce62acc34c865f000a0984091411f9cca16a437c811e82b7036466281c50932354c0078cd7029a2a5c0ad852f1246349a0adcd53001e335c06c8cc5038a0534242838701462acc54b83e5129206dc0708ab512d212547518e2b1cca0f8472089ef0aea056c75a82e90b7e109c107831f086219fc126864f087a25f46ee415b92d2196c40f8a1711a609e405e80e304ae056c260846510cd047e183864f0401038624c8d53001e314c37480e10a5e349c621812a81c30364556850d157211140708a450f69038606c84a91c822acc24a800f19ae314c2258485198a26c422086e91d4638ac0518d531cca0f944a481b707c227bc2ba80e1188626cc69340e1956612547518e2b1cca0f4c4d5864f049a116c3c780e11c8d04561888ab281c310344978ddd09ce24c205dc969103e1bd450b8a830176047c0708114833b1434080839504bd06460db80dc82ab04040fd40dd9cca0f8406e411f942e1bd432d807910b903667518ab3092a12a400784d1093238ac0518d5319ae349c06c8cc3038a2a5c54d82a912460e1c297839b0e660f8408f8d53001e036466181c515360aa466b83871a4e13440518ab3152e248c1cd8733093214bc1f08ea3092a1ba47158e65156a25dc0298c531bba310c21e89b30ade10342ba89a3049a116c3c78e411c8d047e75a82e9023e171c0aa8c43043905561748ea3156612547158e65156a25a44be8ddd087a15bc2ba85bf084e083c18f84310cfe0934720864e81b32ae4222850d00760b3406c85cb0ba22acc55a80ad0b1a04dc1db8479090209843da84b3097e000c0aa8157885e068a06ec9ef0aea16fc213820f063e10c433f824d0c9e10f406e86f8823f39941e989ab0ade15d42df8427041e0c7c218867f049a268c497840d126203760ab8ddc81b3349c7518ab3092a12a4051800f0dea134424c8e2b1aa6399466b8e4105d2037475a811f1572111405682cd0076143410382b7033a0b9c17b846b030616341db825f01820b840398a730852036208fccc3038a2a5c54d82a912460e1c297839b0e660f844f78c430aea16fc2138217063e10c433f824d0c9e26ac21e86f907a637746f985c713fe1444325811f0439037669386e9001e1bd424c8ab31aa62ad450b819101ba14bc621835e81bb354c0078cd7156a028c55981d1070e073c4a482d5142e1bd40c88c531c82349c75184950dd212a42688e2b1cca0f844f7857501ba08dc55c84450a1a081c11c858d026e123c24042379986310c4d940dd950639045598ab5092a021c7158e6507a626ac327824d08c61e3c723892f081a24c46ee8df30376259406e8648823f287c55a8ab312a21bd40d4840114e2047c1b641d18dae285c37a84d119ae112c0a68c53038a130419f8cc30e2e27c2060c0ad00660302031c037079e01140808063061a0742100c57508e9028e55c844d01462a1c0b741fb806e0f3c4d341c786a213e417e41b389f20d5c2f483550401028e55c80a30a462ab2051caaf1566003c0d98ddd022612a40518df30b52126426884951c562ae42ea8d531cca335c11b8ab3156a021c00780090dea2ae42ea8a830dae285c17580ad04fa0be434d8885038e1d24076866b0eaa257c0fd86bb0ca20ce427842379d6a0bec1748cc31c82071454b89ef15360e1c1f289490ace26ac327824d081216fc69389230a5e1aa44978e470f1e092421b8217063e106c7518684843b314c374854083232a0c40f89690176) (ReplayFast.packedGroup 6 0x3e40e2814d0ce20e1c6218701039e2a5c4a489230ace14bc4d586a9082224bc2ba834502d225644d98c530f46183a07bc041003a2acc22e80ad00f22ad46a9800f07ea162c0ab8aad0dea2a344f68df3141e2abc559898f131a12646938e2d09523ad40248cd70292314c22081cf129212f429783e11c822ad400482e91d4612643748e6519ae2ab466184bd09a206a407b852f135615bc2ba85bf0c9e093433f8431082a083c2158ecb0d0a1e3c723892f1262310c4d9415795660c941dd83b5080d04ee55983250b1610b4222850f03c603942ac4079803a1754020835101560e340b1813f031a0eb430582e9027629740078cd7074e330c0e28aad09a205341c386f509523ad46a980491cca2ad454b849507ca25243748157148e29244f081ad00f23a8c6218c53041a0f845578d27093e13244d983d302b6162c185415b9c56056c4d58ddd0ade10342ba89a30b7e093433f817901462ad20bcc9590bb21e3c342841b1d960b8c10782f3049639042eb4157808204ec42f8aae8157008418d80aa82770074099cab308ba17541c683eb080d015e09984b100ae069a08ec9ef087a03a62ba864f01d1043e2ba80e9849a00be75a82e904b500760178ab3003a2aba017c42d00822abc3bb86e3005e168c23080ad01d20b3401d850d07260342074c00f00822abc3bb86e3005e043c3748c53003a38b475184991a4e052c17484a91d6a354c0248e6519ae2ab466184d1038a05341c381cf129203a42d1830a81d312f429783e1023a377418284bb1be60f4c49880e8823b39941d480e90446310c4d9410f955e1ddc55a8107103e183c3d0831881ef07140a6838713620f944a487c918860832074c9ab09f9032e392841108be11ea03cc98d131e27940a4402783560d4401380d080a71f1c3e6826a808303a40208aad14fa0e62020c053156a0104348857f0ef21dec440896909ed010655c8445021a03a42c583250276014c38380ad085a2ad4557807905660a840158a2d051e01dc1d7850f0a062ab424587fd021e04e455d85df117e041408180410cea1a3203cc00f19ae314c22081cf155e126469386e900a603a455a8c4306be273440986551c822ae4751813b0e0e04747328079155a330c268810f0a823ad447d83e1019637cc10b8a67054e38b419e8ddd13de0ea42ba84548197014c08e800f19ae314c22081cf155e126469386e901d22ad4621835f139a01e46618aad09a2150447d83e10276043c75a8e4115721114174858b064a3a8c25480ad1cca03dc0658e2d1bba081c1f983ff05921d0c0bf89d3082d04ee07481c6825b012c2394121849e28b208ac03b0a1a0654190821481ff2ad44c488c681d32abc24c8d27001e335c0968aad1986071454d83871512014c2688e2b156604747328ab51d462044621821d01d21ccc47d83e101fe043c75a82e9092a04540078053155e04b45568ab50ee203fc32a8ab30012204c2fc86930d2a021c37885ff112206ec36a87b304d219441848121145104566f986f90a09043621985090b960432087c8130ee217e4349869504f62a4a07fc053023a003c0968aad1986071454d8aaf0932349c66b83871512134455a8c43102203a43fe8733043a23ec1f08ea30de238ac5598ab91cca175432a849505d212a409f82ad1c8227bc2ba80ff1d6a043c6f98ab30376259409d8648821f2acc24a8aad1c561be4327824d0b8219fc21b820f063e106c342878f1c8e24bc3548ddd13fe043c28881a1022903fe40987710bf21a4c34a86f101fe09ec180834710ba2204359413b905208e2096c0ad00a62ad41668ab31572143422286550f6a04dc3d3819d000628b4234815681b305d4096405380a62aba05fc1e3145d02ee2c587bb01fa114a05bc50d064a09641488391079209440d886b101c9028e4b2864880a703642168ab900a62ab441a82cd0076117424983ad155a143445f8179036101e655c858b00660ed420e4053801e036455a80a300a602ec03c8a8715720ba466b80bf1986071454d8387016e390400484a91c5a3a8c24c8d530276283c0d481b71292073a0dbceb5090a13440c8852f152e248c693413b956a01e475a82e919ae330c0e28a9b090a37cc72086f5103e38b47518ab91cca050409d81b719ae330c0e28a9b070e134454b83e4836f25240db8aa113de15d42df8427041e0c7c218867f049a193c4d58567032637720d4c4450dea162c192849d0276201431c847d0ea6143c477419393fe0a720a0c753110503de2d482e90dea3a8c55c8e65023e032c09d86451bb901e637a881f142e1b5c5418279069218bc03c830f0f8a189205fc0d915720c942868445114502de00780a300a61bd440f8a1f035218dc42081ef0c6e287c55a88910ce6002437a8a8d01ee27f438a86eb151602dc2a38a6f0281014e06c8053155a0842029c00f18a602b437480bb1c5a036455c80a31aa6335c2688e4100a606fc66180bf1886083205fccd718a6112c24284d10882330c4d883e5129206dc5508df309523a8c24c8e650df20c1c2ba80bf0b8e310c693821c817f0ba46f986f51d462ae4498892f08be391c12681d90f1e0d7409d864512b1014e00780a301b202ec05686e918a62ae47518d53037606fc0fd8d53001e335c629844b090a13442208ab901b202ec55a80a3112206fc66189b107ca))) (q (ReplayFast.packedGroup 6 0x7044f381e70299031e03986a481831a940ae40bb840620b205bcd13139a06bc0e540a5864618740078d12811b0be44098606810f1634547406180c208fa00ec09301320072029c67f00a501e6498807881071be42ed89aa80f312a439240778952103a029c4370d0a106c029405d93de120a02bc18f0055014e18f820e809307c4465400785ce001a020c931005312a449740278ace0ba475a86a90952032a012c9ef135603a2011c78f09ae06f200ec08d1585003e020801d001e008c47a8ab28047003c020801d0046131c0128ab5001e010400e8981004629fc44d8151014a131c216828b1526058c05d814a804b1e445564023885a29f40118ab5003a0104370842d064a003c4c0877d09f20ad422184dd01c9008e55682cd007613fc0bd805d004d00760118041156a003c00e8aaf10be2154012898f0fd62204178401d80520074286800f0082008c2938a5d14fa00ec1668083155e21a451680770aa6015c1288a2d019e07541d7815d164a0c84248878108061492014c00f00822ad401187fd155e009642f885509961ec2011cab314fa007416680330076143412c85df11860f1430082b107260ff4411401d8082003c55a8aad0ffa2abc3d886950d2600743628ab5155a003c3fe80410f621a5434980f9112e06b43788029026627aa00ecaad156a003c55787fd0f621a543498172801f010455a800f0046007444d88871132225c2f4810915650076020800f003a2334557401d956a010400e800f00462acc28683250b161284012842d00760b3450b80ad016d009650b89810dc2230421681990365008e0078a1700822ad44c08aad0dea289c14586e1003a2abc3bb818b0fb62acc2d1842d064a008c44d888101fa058c229802480470104556800f13022abc0c58a17003a0b3c014400f8082008c2168ab3018e003c4ec885f155d003e1748ea3095201040248ab5004610bc4658df30b5210b455984951c561ba403c8eb51aa639940078cd70b2e314c2208aaf1a4e073c24c877714f225241ac8c4306be14bc3e4869d0ade15d42df80c10082008c2168ab3156a00740298445155e1ddc217851d12ce257c06382cd14ba02b438d871f010e27e432887af08d21634421819c8183331406040c780a600cc1668023085a2acc56c80ad003a010455a800f018e226c44c850d01562abc42f86c513c6277c0b1815911fa20d417c80d8818f12a40208049156a008c21788cb1be616a42168ab3092a38ac37480791d6a00746a98e65001e335c2cb83f518a6291c52484411d46310c17480c700a6010403c8ab507ea1434011842f085a2acc28e896712be00745248a4708c20b3452e80ad0dea021c4f68533141e2abc3288701120210d41958081064e1dac1be80770aa60752063ccc5066a25245578d2706b21264095852f0f921a742b785750b7e0306720864f049a19fc2188415041e10ac76586850f1e391c49786a9126237744d9865d018d014e1748ea31aa6003c66b8cc3038a2ab4268814d070e008c2168ab3152e0f944a484a90082012455a842f119637cc2d484951c561ba403c8eb51cca310c5578d270932217c491898d131e14bc4bd87c90d3a314c2b789b30aea24c42df892f1346093433f8431082a083c2158ecb0d0a1e3c7208e468047008c01d82cd015a0074020810d088a28b40688103020a01dc2ab85530b02156c15b84b905ee0754424872302e1008e011801d00822ab4014805313b2217c557405380462ab44ff8ddd008201246a9800f19ae330c0e284d1029a0e1c00e8029152e0f944a483b905d23a8c37484a900f23ad4732805300462ab40208ab5003a00a44b480710ece1b14557405398a62abc6938499124614bc62183a91366088c39282bf0aea16fc24a82e91d4612a47328e410c9e093433f8431082a083c2158ecb0d0a1e3c723892f078238ac10b8958805327fc09d4023955e126469384a90082012455a8053112237cc2d48899112e008c4438ddd113603dc05686e900f23ad400e8d531cca003c66b849510be1b14751846102c61c4c17480ab18a6310c220835f1512273429785670d521c9415f85750b7e055c166803b018214342ab836f0051055e1748ea31bba335c5568cc309a226cc4ac83e31346093433f8431082a083c2158ecb0d0a1e3c7208e4680ab28b45104053803a010403c8ab507ea043407b8a4908c202b4557800900aa0b3401d850d145a020c0688077075e040c08285570aa616042ad868d0972116415e81d5032e27b417c81a3141e014c17f4055808201246a98079156a003c1fa898d131e052455784990dd203dc6218d2706be14bc66b8055039e25241f08c53092a0ba4751846109523ad47328aad1986134437a89b3151a27b41e98df312621c9415f85750b7e055c715892f1346093433f8431082a083c2158ecb0d0a1e3c7208e4682af3ad41748ea31cca01040248d53155e126400786e91886349c1af852f19ae01540e7894907c2314c4d983d3095237cc4988725057e15d42df8533015a01e400e858b1c82193c126867f08621054107842b1d961a143c78e47078225644be843b059201fc4218a2d06d21c8207bc6e9095201e475a8041156a354c0248e65001e2acc71680f71136221c4488899112e37cc2d48df31bba2abc3bb84991a4e335c53c8ea305d217a45568cc309a2) (q (ReplayFast.packedGroup 6 0xc0c026c24f00f900c655581b3010e012c4ff850f008e02b4103889b13b20654053804d009e031c12f8303062e10ec0ae8251000600dc23b85fb07120c9c18d81f1150202ac14c816304ba2204557812702da00c2055c5a70eb605944b68074814f2aac025850f0366021c4ff889b032a081c2c680a704be04cc22240a7836616341038aab010e012c4ec850f13fe226c0ca8071059202ac55589ff0a1e226c0ca80ad059204e409a825102ba11dc0018037064e0c942fd81f1155e27644eb8a79117a22540538a55110219c406b84b5010224fc1f381230062244c471882e81572294386823d01022abc53c88bd112a29540558aaf0a1e163448988e302a211144218710815702ac0ae81330889031e16482070b1a031a055c037079e17ec23b81f11209012e09f81b300e2012c4f5889b14760fec555808704ca016c0558d53027e2aac0d98047040e01c4043804b04ca0fec6f980f913d6226c6ee8a3b09523a8c24a8e41021a39941648d1318a6082c0e0858d085a10a41b88e2b036201b44f7857501921634555813308890326064813f14d5032675a82e9065a0fb451085bf01920ecc21c815501c22aac05682f501f62aba070ca9b13ce25242b389ab0c9e093433f8431082a083c2158ecb0d0a1e3c723892f0d52068409b850d03d229ca055c13f0366081c038804b13d6226c51d83fb15560b242c6810703e20dc4070813f03661634103804700e22aac043804b147627ac44d8897111e0b5c08381f1059202b41b883fb00da06c456c842d12da0594222884301560cb451080c90006011434b85930fea020415280f50cae0a12070c253077e01140708a20820f04fc0d98071009627ac44d8a3b07f62aac043826500b5031e099897900bd016e2c684451086094428f8a20809704fc0d9820700e22aac05682c90b1a11844c6898f0266012c09f80711519012e12880770fc6255406382f10f4a07c4128858d03a6094c05583ed0546006c025805a818f031c0b1807311021a941ec80cd13da28bc196853306ca01b2063c461155602b42c680c7052204bc0d38758818f09442c68aab015617ec398803700b501de0d9858d027e2aac10384610266011c16482511be626041748eb514823a8c720802d1aa601dc0f88107099e1c7433c40779aa637cc09f898105d23ad40d9858d1556081c23081330952021c24a8e411a26011c629820b0382094403b898108c22aac05682c9040e013c2a2853105de157c063407799ae2a6c4f380b5129216a46f98aab040e04cc2548ea31cca02b4164802d0dd2314c62181a70a1628bc121813d19861f2403b81fd0aea24c403c85bf0c9e093433f8431082a083c2158ecb0d0a1e3c723892f078238ac4ac807f13a5041e7328aab085a38ac24a84a91a26314c10581c10dd2310c0be80b50b5227bc2ba85bf13ce252466182190f921a74327824d0cfe10c420a820f08563b2c342878f1c8e24bc02086a9094e377466b897f06c614c436c405b80b61d62038caab059206b2023caaf05b204fc0de89690ece01c40838a79088a06bc489891703720b444f48145008e143c33987b50006063c30a8172837b2abc16c8277112e22044bd88e10cd906e655582c90359031e16485c90b76031a0dbc5fd035b2aac38586f50231031e06385a6810f021c556413f9556003c2c682c9040e04fc559807f035a0902090c0af0241069609c82c900fe0e9413980cd04be06940028a36836b330c66b8c43039106ce0078aaa8363226c19988b300d904fe55580ad0592115c2c6813f0092057a09fcaab0592175409f835101561d3403984570f5602b429e825f08cd04861a885210a7a288409083ec835f2ad44a98546835b2acc2168351089a13e4192863902ee206c20241ab80320c6c165419b8e56066c48741a985ae2ae20d3c1010f7d068e55684d119ae330c0d08d530d22314c62186e90505068655684d11986071454d8cd7152e0e820adc6a902b505e63a9874f01d9057e516884302f100c6134803102bd067611384668333314c374817c83072acc12a8590805b00b45554125801e062c27085a3039900b62688aad033204940f8802d024a06644a88ab4805b00ec2688aad0a1a290c67481e7005a0c843c08b26824b1344556850d0306067409b81e7024a16f4557419d83062ae40cc84d1155a33ac674875f0eca295452c81a103062ae40cc8ceb19d21d7c3b2819c834300ec2868ab504de147444d838b03cd067652c8a55156a09bc4be4183801e13445568087810e2ab40c180e483332acc555807f001e134455682c7148629143bf81370b3e081c5578ab914f2053c3b0418f84d20b620c6c1b50372128a0c5cab904120fdc53c8aae82ff143c2b2417989f228ba03ac2c900e905ce55786cb068214da075c0eb0de20ae2006c00d002a229a0b8c43d13560f7447d416984a21cc20adc92f0951055e13a88771219054648a8aaf066226d4134414b9a26335c66181c5155a13440a6861d03ee279c0e18220816f0f5c05b413b81de18fa099c061026a122a095ca1f0d9209b45424109957229e42b94067801e0b2403f892714f204d42cf83730476019c10482890e02138c33880fd8b3e11840d6831d0fdd03e66ee84a9022616a207bc6630f7a0562074c19f19ae134428040e585922ab441d811881b337741b18a2c8197) (ReplayFast.packedGroup 6 0x1eb409c81ff007a0344057842d0d49043e07e8aad0dea27fc5598aab09e604e410a410b821603f45568cc315662aac0f7888703a227fc69380a5155e39040e28d1303820c8c4f386f513da1cec39e873705d23ad42be859f00fe3a8c71682df0f5a090402f81390c7a11440ff8741125a00f417f89cd01a21f9c6a9852f0321042e2798139042903464a38518816703f455689ff156a221c37a89ed00521cec39e873707ea2acc0f7859f155601fc0b282c9021e2aac55a888701fa2ab44ff83f501e61bd40b289ed00521cec39e873f0e6e1184559859f04122abc0ec80670222121c06882c908c21bd444389ff00fe05840598a5102161f540c181bc81a3198c068831d095e05b430180a6821f0dcc02f8aad027207fc3148aaf03b20544088848701a32ab437a888713fe04e40ff862914a2042c3ea8182805300a45438ab315561d0c068402981fa330c0e28aad156a07bc68981c11536279c66b89ff110e07441538df307ea134471680091aa6043c4a48e65005203f4556888713fe0fd407986f502ca0522014cc5301d21be43e484a7126200a205dc2c90175028644b80a103cd043e05a820d091216a2068cab300fe0b2405d82550bd500a67518e2d00520342004c13301e60022050c0a1044100263f1800881fb2acc55580ad0731035e3838784819b23ec01684d6804f04bc245401f93da27244a74009955e2aac00481d905360b2453e86e309c606bc2d18461085e057a004c10f0266035c0d4811501fa007c55680cd0266035c0d4827110d63a8c004800f1a26330c0e281c11536279c2688cd706d6399409f8df310022a5c05b8233154238b43e4808305d23ad4720802700ba37747298e55110e179c0ef87d0822b23a4557410f82122aba07ec01f155a003c555813301ae06a4164886b05d23ad47518009156601fc7168d13198607140e080cd1536279c2688cd706d61bf4732813f1be629f407e87e518862a5c06780b7021e08cc550888713be37740a084a9085a159c4d586a51c82059c02e410f9986335c55684d11556310c2d680ce81fb007c55680cd09a2003c2948c530dd206d206bc01f155a003c55582c900122acc44c87d5014211842cf807f0dfa29f41d286a5028e199c1d7850f13da1cd427a813901fa08f2068c411068a043a067cc530dd20722004c00905362aba004c7191bba04fc6f9801f155a003c06684d11986071454d8d130382279c66b8a97016e159c24a8ea30952035c55580f90dfa39941388127155e1b8c0848009024603cc06789df141e28d2067c0cf03ba23c47158e410049033e098864713d903360278aab059214c406780d1110e134c28c85e5019a0da41bc86d881a3033c09f8aaf0a620424079846105361b8c2d18aab1086034408a8531155610ec49c896900ca029a08ac4f7113607744758ab3064a1cbc17240d1821211844218531073a14644cd843b1136280c12f861a819f2abc298810901e60a6c37181d9155610bc0e9839d0a321f640f381dd0ce210b448488e71565019619683c90779007e0e78aab05b600ec09f8aaf03b20a6c53e83f709be11842d18201022a143409b848106de033c18d883b0db609440ae8065003e03440e983851501073e55588870e322acc16687d5155e019c0848a7d08c201fc09b86a5019104fe44881ea824f049c09f84de837b1a9406441a5849a014a0bdc1f113350466556817b0231060e05681a4817f02fc555411587920452058c5bb08860e7a035c0b1002a01aa008c011002e060a063c2070379004e0638aaa801b004c006418b840e062a0e6c2c9001e29820b7c1e9039e107a055c0ab155501f603e8aaa81ef003c07b4021804205ba08bc1cd022d08860ec840a808f006402341a7834e2aaa0f3c1d903cd015e02b8aaa83af075c09e40679556019c55c40078592001a05dc00f017504a61018128843b003c431421b840e00842834217801e1c3210ac00f1149083e0078d130626070205bcd13016d083605a8aa08403143446a41fb92ae01da09eccd70f2a04f20f4c1e9041d003e0078aaa83df003c55541e98a6a008418f40d781ae2ae2029c02100a503f607e8ab883cf0b1455c41d994f22ae20c8c0210321047e010811e81bb008406e41cf8042109a0e6c02108b5071e01081d8837f0b6455c41bd8d722ae20dcc60d157106be47f8ab8831f008411c414f829e2ae20beca33157105ce44a8ab882db0a3455c4147828e2ae20b2c33b157105461698ab8828b008429f413f94d22ae2099c98d1571049e52a8ab88247296455c41078f122ae207dc78b157103ce4c78ab881c324bc03b40d7955e008426240cf9556003c10286c08193167c3b0402180422ad201ccab31c560afc25588af0071008e0e2814d0c3a39947208495152e008a063c2c900e602c406740779c821254495404d80be0572018c05f07b100860d9803115662aac2f580210ae20fac555807f05922894416815880972884023c01b07d900c60d98207155602b42c6804b0a1e00c42228133008e26344c78a2f034e012417887e300ed011e09f8aab03661634023804b0a1e00c40438445040e04cc03880ab13f227f405682c913d206dc3c98a1d018e000c00d83cf008a0324056804c819303cc1de829906662abc53c830d121213ec4898172818f11143da40ab820228ba053c0ad04be)))) (q (q (ReplayFast.packedGroup 6 0x1fc05d858d089a086c01083e9075902561648aaa8123173c04d8144811f344c1e681d70d52126c020408589f20652034cd130742056a033c00300120424557405d8022390424a805c80c716d4070405b99860c8a02ac495131500a67208028807b1c9415f4037955e000c55582c910d6285c55a891d035a27a2003c297031d001638388130e91000e1038ab5088a1eac2c68aab0592043406480c1015a01c4001810101561d642878b21025e025410e8073018a030c14885fb010a0a74299805480072ad40d98071155602b404384450f5600140038003007a25a403e815d085e05541ce87570d421a7c351874504c61d2c485890d0a66065c01b403d800a11143d5815d156a06cc689800719ae07dc629844b13ce000c00280d11c5601c455580ad0dd2021c164802d088a1eac75184a90b1a0ba40aa87571886119c03e850b010210bc05b852d064e266466180cf1bba27fc12388ad050d00de41481ec80072ad40d98d13000e335c0fb82e91c8212a475184450f562aac043807101a238ac002803718a6112c4f380111226245c056802d188601f4285815d07ae02dc001804504d22abc01e86cb1be622441278062807b1e7c0d98d1319ae07dc629844b13ce002c1198011092a2abc69380cd023e3ad45258a83142e0be447180f5134a27c201bc011156a2aac056896900fa05742178003073a09a435086a30d9a2aba003c005000e2aac05684450b1a03243d5815d006e05540f08069007a12b41cb80d4807b2aac05682c9091608c42334007809e16ec2988aab156a11142c680c901821eac10e807302ba0a4404b80b3006e0cbc44880850bf6093c4cf400581a22aac05682c9156a06cc22287ab0022163400d84af0642159419682430a0624d448d80d3043a01cc002809f013a001c2108423084a07e404881f30a62013c557808f0152184c18b400595562ad40d980ad088a12bc2b2801b01a603a46ee81131a260b241218cc3038a0704621832313ce1eac2c68759025e0874039829100220c8419689351236140c043817f01a238ac03886e9019204340168ea3095212547208e6505d200142148675007a0cb4257801b088a14c4557834b144202a41ed403d99ae2a3454b8df301b602dc2b389ef019e26ac2ba896902f6193c6a9824d0342019a002caab156a06cc0568445095e159400d80d301d237740898c430f5616343ac812f043a01cc148801106420cb449a891b0272140c1648243010e05fc00280d11c5601c437480c9018204340168ea309520ba406a803d157613d408d80bd0a62013c557805b078e02a41ed801d0b9102f655a81b31a26330c0e281c10646279c00884951c822aac66b87550d762a5c05b80cf12d202f434486691d6a20a40ab80dd0a662abc0d1876314de11c2074c3810705033e7328e41002212540d98d13038a070419189e70afa08cc55580cf07c227bc2ba8c53087a193c12685c1038e05bc03b8431125e103433f86a903fa3ad46f980ff1aa5034e00d84450f5616343ac8aab059202b4118846681a306cc55580ad088a163406480c1021a0b243d5807f085a0c9412080d3012b02ac081810504be140c04a8ac28193081c2e885ab028903060868281042e2802059c53105de025e2dd85a6810b139400840679cca2ad4008842f085214741fc83df038e37cc0fd40318e4a117a014c40f0826125439640259c5a3904183401195562acc03f859f005210b41928025002217cc01882c9017603dc14881688063009455581cd15650096559802500ce2aba012c097004a082427181d9155d00960f78aab00522acc192842d004a025c395859f00fe0b2405680710062094435780850a1e13541fd806c804b2ad4555889b156610b4192872b00fe00944b488b90592030420c81bf155d009604b8ab300520c94555842d004a13640f1402581fa330c0e28aad03de344c0e08c53033e279c5558ab300fe167c01485eb1cca025c44d88c106a60d3c7208ddd022612a47518e2d0c7a0b2405d83ad01ee00fc0128109155d00966a989490772285c08e80e9038a344c0e08c53033e279c01682f501e237cc06d8599004a02dc2b34097955600a4559842d064a167c03f8461108602ec05f809705220d94009409788c22ad40f78ab30b3e00a44218aab085a0c9439582c9019202fc12880b30a622abc0ec813300fe1cbc36c804d0832066c04b8671144206c445b86dc81932ad4004846101fa07bc559859f005221ac4218e65155601fc05d8d53026603cc7208ddd022612a4192842d1986071468981c11d4638b410282911a4e1cbc31e80c9151225241dc811d004a0a5428a8c5318860342064cd3d043e0322068c6e9043102ce55a800908c203f455681ef1566167c014886b10863994555807f0176354c09980f31c82377408984a9064a10b466181c51a2607047518e2d1536279c4a483b901660814148872f0c7a047401280e90ace314c28a8df2816700a45558ddd02262ad40048d5301fa330c0e28aad03de344c0e08a9b13ce25241dc86f508c22acc2cf886b108639941648e41085a0c94254807f1d4638b405f850f151a37cc2b380251caa0b740568030805302cc10380fd155a2ad45598aab110e27fc05986f513da00a439b810b01fa2ab45598aab156a07bc44389ff01661bd44f680290e6e167c03f810f05be) (q (ReplayFast.packedGroup 6 0x12a46938007029637cc01585670046354c6898cd7001607dc0168cc3038a053433082331542187455680371d46399400e86a9152e1232015caab004e001c55686f5015a377455a802b04ca0d8c1b3836108c2069c3db402b956a009c0038aad0dea00040088025032614cc025402380122ad2003c00702ba12bc019802b0651001e5558007006a011403f8e2b155604043ce801b156a00246a98e651136009c008803705d23ad40078d1319ae07dc75180011be602b437482c91a4e310c06c80d5062602e453d80cb041a314c0118949027a023c2b386a9087a0d1401e822f049a0252003caab004e00dc1748eb5001e344c66b81f71d4600046f980ad156a39940048d530086097c0248035008a01fc71580d5062602e4065820d1292011c44380070005011e0008ab5049e011a024c04302b9011655580ad05921daa021caab0dfe00ac257832880572aac557809708c21804039809c804b10ec4bf401d8e4a00942ba802f00aa0932006c1f507e100060138a1f0022000437a8ab5112227240294001802213940078d131a4e00b40008cd7198a07140a6861d03ee19840138ab5152e072c0048d53016a076c1f084d71cca2ab401b82e91d463ad46ee8211075238ac0b8800280032aac17a80ad05922abc04b802b00922ad4004889103ca0af41768189030a1d6c10480c70316021c18d8001001a02bc28a85a30086013c2988251008a029c148832f0a06142408184af126a0d2c00e83c680932aac164820303020b0a015cab5004e2abc0088071112201745558009015a00ac0138891002201c403a85a300922aac44882c908c206da024ca1f0ed228bc02481a680bb019c2308a1f00a72aac05682c913da0124516815d075e05fa022caab015a09440088531009e16ec44882f50592119c039875b05220c6c19783c70876093c4bf806f017e22dc3b4402b9556009c55785f100ee16ec44880ad0592025c10482050556062c0438069014202bc2d18515014e00ac148804f0a62094400d8321065a12bc02181d5078e1d641a685030a12026411380930c76119a021caab015a0b24055819d0425009e55580ad05922abc04b809100ba13e455a8009004e061c17a80750c12021c1048355063601a4021870f044e23ca013caab155e004405b8045015a0b24029808d156a009c07586c9012e06ec051402789de2aac22184f900ba009c190847701121b0a013caab002202b416480530886173412f8085064e0c94233807d010207c41d18aab015a0b2418d8091156a00243038aab04be02b4164846700fa01cc21481590cca009a042caab156a0024056825f0592014c30385cd09f201f421486c30cc9014e55584f904060814133805d0122198c18d8477089e014c12f80890d85014e555805d012213e4101820504ce198c18d8477089e014c04486c280a72aac0088045015a012403e4045816201141a88ab50a2e2794127404595560d4402e8085156a0944058815d008a0d44557809700a600fc02682a31102093a058caab06a20174056808504be01f202ecaab015a0b242218ab50012017412f80b108cd02de55582c9023102c655584f9015a0b2402e825f098601f4361842908661994115860681232aac096406f955e025c04880f480872abc04b80870d8500465558ab3085a0b2403f80ad07b2004402e4009955e010c04b800900dd017600d83210595000e001805c815f000c07940a9800621aa050c003026500260018008813f000c050409d8006049204dc00303cd025e00181d8805f000c01740958006096a048c0030371022e001861e810f000c0a7407b800616da03cc00307dd01de001817c80df000c27140698006137a033c0030b79016e001817280af000c26f405380060fda028c00314a1013600181068087000c14d403f800603ea018c00309c5003600184de800b1aa42b38e41000a39040064025857e0092011c2af155500866f98006801b117c25440079bba1b4a002cd1307421aa403c84970061000e00181b3010e2aaa001c03f000600dc0018021156602542c68aab089a0d4400282070baa0aec46c86f5000e00142ea8aab09d20f2a003c0ad155e04ec303808d00de01440488a4b01da03043f840058baa000c0108ab300f6285c1a888d9155e1b5c06b800500a205e421d8207000d000e0108ab30006008c03d8003155617540c3800d016100fe001845700422acc04a858d007d008e00185d5004500fe37788c703e202bc0af4023956a06cc557804d10261bc40218ddd1a4e344c66b81f709a2000c27c82e908ae3ad40108ab3092a3904715858d15563a8c73282070192086c53e887f025637cc25483510dee0e9c06080f9032a0a94661805b08ee27bc54b89e70c3a0c6c2ba81cb09ae1d342df856702e200fc02a824d00a6008c11288d70f8a15240aa404d956a2abc00184570b1a081c43f802115662aac37a804d015a03bc095404d9aa6010c6ee81b31a4e344c66b81f709a20ba40018eb500422acc24a8e411c562aac7518e651be60e9c07c8cc300b627bc54b89e70c3a15d41d081cb00d216fc37c8077068a0692021c003156a221c22b87ab00422acc04a829302420f0a010cab50042019c2268aab036601fc04a858d09f211bc21683250d8604bc1a8817700862ad402b806680870954021808b040e0132010c0031556) (ReplayFast.packedGroup 4 0x354c0078001113a349c0058209041e2a244a48d130b0e08cc0038aaf1cca3ad4026803f0022168c03380b90c3a14bc1f080a101c60144230813505920dcc71584b1003213347518005002e06ac18d801f0d8614cc50f850d1be6070c148832f0f921be42e3806d126201041bb89590071004e55580730592274c23f837f06f6004a001ceb5003213347518e65087a000a002c00f113a349c68980b90c3a14bc0b08e2b1d6a00642668159000a04a40e185c707a6020c00140119556003c09a82c906e638ac00c84cd1d46017c421807308c2111c22180e500e209946ee83b907aa0084001400b80022abc2588135012e015c01885a308c2122a003caaf026a025c02d809f00ae118425885a3091500161018175089100065558001000e013c0568251000a2ad400d8a7b034e057429880b300ca039c13f4005955600041288007009e2ad400d80a71556009c0088321156a00246a9800f1a26314c10581c118860664330894900020834732825109523a8c6f986e9001610ec12780250a3a37742b380290aea001401d8780800b2aac55a80091aa6003c6898c530416070462181990cc225247328ea3005a349c66182190b320d0c3548005049a00bc0458063022d006e5558aaf0136058c059400b803600040a98007804e2abc008800f0002))) (q (ReplayFast.packedGroup 3 0x83c5448949046600442d1806708c200140a18075000601cc11a875b02d60634197400395562ad40048d53001e000444e8d27015a002c104820f15122524689858704662abc7328eb5009a00fc00885a300ce00141608cc3014a14bc1f082c905ea181c03a8461026a0dcc71584b1000637744e9801308fe0c6c3ad400595562abc005803f156a00047328eb5041201340048d53001e227469380ad041e2a244a48d130b0e08cc00885a300ce01440b084610b36165409a82c906e638ac25880b90c3a14bc1f08005002a01cc122846700b2004c6ee80030c0e144c17b80df094a01ac03d800d00f100165558ab50012) (q (ReplayFast.packedGroup 1 0x19c2d18061006e001426d84ed0901001615c84eb0915000e5558001156a2abc00781350012354c7328d271a2622742c38eb50962002c104804d007e) (ReplayFast.packedGroup 0 0x2aac00080ad001e0b245578ab5001204d400180a9018e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000810008400000000800010000000000000a00440a0000860000081000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000810008400000000800010000000000000a00440a0000860000081000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000810008400000000800010000000000000a00440a0000860000081000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 31, 53, 54, 59, 77, 79, 86, 90, 101, 103, 156, 175, 210, 215, 228, 235, 250] 0x4000810008400000000800010000000000000a00440a0000860000081000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
