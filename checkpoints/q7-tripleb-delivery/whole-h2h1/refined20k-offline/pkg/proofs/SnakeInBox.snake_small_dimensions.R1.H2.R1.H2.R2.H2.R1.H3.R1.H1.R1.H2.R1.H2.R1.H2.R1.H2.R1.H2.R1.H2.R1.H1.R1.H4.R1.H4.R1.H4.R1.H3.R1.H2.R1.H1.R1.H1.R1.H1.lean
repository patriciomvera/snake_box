import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1816fb2a8)) (leaf 0x1762bc5582b)) (.fork (leaf 0xde17c2784b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d439865) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2bc5588f)) (.fork (leaf 0xe214426811) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16e2cc53837)) (.fork (leaf 0x1021842f859) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c2344678cd)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b3)) (leaf 0x1da2b44682d)) (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45a89d)) (.fork (leaf 0xde1a433827) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744888d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1942682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1622bc568a9)) (.fork (leaf 0xaa14c22815) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e460881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1822e45b839)) (.fork (leaf 0x1c619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61dc39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 33, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x17a2c4568a5)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762d459833)) (.fork (leaf 0xf21642a819) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ca38c52865)) (.fork (leaf 0x15626c45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de2fc5782f)) (.fork (leaf 0xba1642a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21a433829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc5388f)) (.fork (leaf 0xe214427811) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee19c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ba1742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1642a845) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ca354668c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5602c)) (.fork (leaf 0x17e2844f897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xbe13c2380f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11620c05803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15e29c4782f)) (.fork (leaf 0xe615429813) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422744a88d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12e25449883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233448851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2bb)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xe214427849) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x10e1d9)) (.fork (leaf 0xf21dc39837) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x16a2cc52835)) (.fork (leaf 0xba1542681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744680d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc35867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x15629451883) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1622bc56831)) (.fork (leaf 0xba1642a845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x2022043c871) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f22e45b839)) (.fork (leaf 0xe619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39853) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1578fe)) (leaf 0x17a2b45282d)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d42a835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d893) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1762dc59893)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2744688b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1642a853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c631461883)) (.fork (leaf 0xf21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61dc39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de2fc588af)) (.fork (leaf 0xe214426849) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43b859) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfe17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x15a29451825) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1622b454831)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023846e8d1)) (.fork (leaf 0x18624c41803) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61ac3184b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x6b056)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca19431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15587a)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xde13c2580f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1a214426811) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842e851) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437851) (leaf 0x130830))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b452825) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2b7)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1a21442784d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1d42a853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f879) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238460881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x17a2c45682d)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432855) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642a819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea1642a853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d86d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431823) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622bc5382f)) (.fork (leaf 0x1a214427811) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x107131) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x10315d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822c4568a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5d03a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xea1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xde17c2780f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca19422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762d459893)) (.fork (leaf 0xf21642a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e63ac71863)) (.fork (leaf 0x19623445883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19e3346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de2fc5788f)) (.fork (leaf 0x103153) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625c49883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x10e1d1)) (.fork (leaf 0xee1d439853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2bf)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xc214427811) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce18c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ea2d459835)) (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61b43582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc611421803) (leaf 0x87)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61cc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18c7112ae)) (leaf 0x17a2b44682d)) (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762744d88b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762dc59833)) (.fork (leaf 0x109159) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39462865)) (.fork (leaf 0x13a2344580d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1da1c43684d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1742a853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1722dc5a839)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3746a895)) (.fork (leaf 0xee1cc31853) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de2c45788f)) (.fork (leaf 0xc214426811) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434859) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744d81d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc59897)) (.fork (leaf 0x10aa13) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822c456831)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x10d1c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x181efc2a8)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x19e17c2784b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d439855) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219422825) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d639471863)) (.fork (leaf 0x15226444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1021842e859) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c43786d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b5)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xa213c26811) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227448821) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa15429845) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c460881)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61cc31853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1962ac45883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb215429845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x104a07) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2644a893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61d439853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1a21c42884f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14622c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x5b036)) (.fork (leaf 0x1be2844f88f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219431825) (leaf 0x124818))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x19e17c27847) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21842c855) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12620c09803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de2bc5382f)) (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10218428821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x104139) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2bd)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1a214427849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf21dc33837) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee19c31847) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x15e2444788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629451883) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1622bc54831)) (.fork (leaf 0xba1642a815) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043c861) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822e45a839)) (.fork (leaf 0xe619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x15e2b45582b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18bf102ae)) (leaf 0x15a2944682d)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x108159) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744688b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba15429815) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3d877) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19631c61883)) (.fork (leaf 0x1d21e434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2c45782f)) (.fork (leaf 0x1a214426849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a839) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2844e89b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be17c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d638c6586b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c6384f)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1d61ec35863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x79072)) (.fork (leaf 0x13e26c4781f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2bc5382f)) (.fork (leaf 0xe615429843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a22c448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233464851)) (.fork (leaf 0x1021c434851) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2b9)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc214427849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1aa15429815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043e879) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x1da2c45688d)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d432835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1762dc598a3)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2444688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215429815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x19631461883)) (.fork (leaf 0xf21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x720dc1a833)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2c45788f)) (.fork (leaf 0xc214426849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea2d452835)) (.fork (leaf 0xc217c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa15422815) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023846f8dd)) (.fork (leaf 0x14624c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2ec5989b)) (.fork (leaf 0xda19431825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x17a2b45582d)) (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4782f)) (.fork (leaf 0x108153) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1422744681d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16626c49883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1d439833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x63e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1a21842884f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1bc33827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e22c457891)) (.fork (leaf 0xb215422815) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x20220430841) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(finish h)⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18ff1862e)) (leaf 0x1da2f45682d)) (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822f45a8ad)) (.fork (leaf 0xee1bc34867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e62dc598a3)) (.fork (leaf 0x10c159) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xea15429845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2744681d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de2c45782f)) (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc6b877)) (.fork (leaf 0x1ba2744d895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1021842f85d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda19416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 107, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fb43118fee82f73ff40bd8ffe85f3263c4b0895e85eb0bd45b742f796f2219c43082e5027e055a17ac78118421e0a179c8a1113e052a178c98905a50bbe3f48aca85db2dcc4688c4311910bae4e089c3170d0ba65ba892f05250486090815685cf2dc44128c3110450b9659c8b41170d0b7e28a8bed0a2d0b6e5048b7885b30bfc5ba4285850a2dda16bc2fb16e90b56450871b0da10b4e5318a3a85a32b743f48aef13162b12167c41917de1052054c0a916e61bec5bc42cd96ea0d1c18242c7860a2dd215ec3b1075a052215bc5110a3201f42a28154827f280409f8a0685672dcc5a188c68563063429942ad96f6224c150cb2716190a4e11b8304852329745328b86850328441404287948e28fc5c3428584d227a4140ca1502ad09f6099813502a909be5b9829f17920a6a136c0a716e609ae5a18b7884d32ddc4f2814313d1099e25d8a3684cb1074211815484c7056c23b84630105097e80f902e83ab075473c425b83aa39da12cc1d51ce9095e0ea8e7284ab075473841918322363a128c1911b19092e0c88d8a849306446c442458322361a0cec19d1b0108fe0ce8d7e847b06746be422b833a35ea113c19d1af1067e0cf8d628443067c6b0420b833e357a104c19f1ab908060cf8d5a83ff002c6a941f9835e33f20fbc1af19f507d60d78cf883e706bc67b41f18336336a0d0c1a1199507be0d08cc88347068c65e41c1834632ea0cbccad0382065c64f41ed8382326a0f5ca33189e28da0f2ca631461078e42f8c1710b9078643087bd1055077e0ad86dd0da107760948b6e83ab39b40008e6e83a72a24545814a83a32dc4416882b13661a9c1ef41cf83e620b2017c3e1005e0fa20ddcb711056303c41441b199a6335404dc6e501362dda0d2c6f916f1067e6ab815d1ab106766ba8d77031f1f3c0c78b72833335945e08d66832b36446c9819383761fac5b841919b0605846c240db81b62dd2087cd431a822ee468b41079a56041c696400b801634f46958d2d0302002c0d381af1a7a043c6768cfd1a1e002c0d7819b1a7a043c69f8d231a4a345c6858cfb039e33aa0c0cd01176e340a087cd2d1a56338c5d68ce48017074408781af19fe069c67881a519c206846688193032206540cc819d0302002c816902b18c1002e0058c6e8303060463e419d833a321a0ccc199192906560ca8ca48323064465a4193833e330a087c1af034e066c0d081a31a2634546808d0319fa33b46778ce319ca33746658cbd021e065c0c98c9d193e3264646810b1915043e6568ca71952043c0d841d1835e069c0cd8d271a52345c0e48d0f19fa33bc0e7ccdb19a62e9c66a41c99a2e34045d98d02838307046448159191507060c98c8c83631ddc5b741af99e6057c67a41a78336069466f419b834e06bc0cd8197032632bc6588ca9193a327c64c8c8d0212322a0d7c1a3197d069e0d08ccc834b06940d1819f198106960d08cce834732dc0018cb8834333140ad8cc6833f06440cd8cb2832306540c88ca2832b06640ca8c92833306740cc8c84833b06740cf902b2052317a0cfc00b18d906760c08c7a833706440cb8ca0832306540c88c90832b06640ca8c82833306640cd9029204e31720cdc00b18d506660c08c78832f06440c98c8e832306540c88c80832b06540cb9027204a316a0cbc00b18d106560c08c768327064463f8193032a408c8108c56832b002c6324193830231ca0c8c191032640948118c588327002c633419198ea06065b58c7080172d9c631400980123034005417f8012302c005417b8012302400541678012301c005416580122fec005400780122f9c0054005800a2e5c0034161800a2e54003415f800a2e4c0034003800a2e44003400180022e3c001415d80022e34001415b80022e2c001415980022e24001415796da2da45c1415596d62d9c5c0414b96d22db45bf414996ce2dac5be414594ee002a0a1c985000d04fe4c08006827b25fc003413b8fae001a098c7d3000d048e3d5800282431c24003411f8e0e001a08ec703000d046637e8006822f1b3c00141158d96000a089c6c90005043635e800682171a2c00141098d12000a082c0070d0a001207fc0070d06001207ac0070d020012079c0030cf60002077c0030cf20002076c0030cee0002075c0030cea0002074c0030ce60002073c0030ce20002071c0090cd2002a070c6610011031632f80088187190400440c18c72002205fc5c7001102f626480088177130400440b98752001205bc3a7000902d61d2800481670e7c00240b1873a0012057c39b000902b61cb800481570dcc00040a386de000204fc36b000102761b3800881130d8c0044085834e0012040c1a5000901fe0d1800480fb0684002407b833e001203cc19d000901de0cc800480e706540024071818a0012037c0c3000901b6060800480d702fc0024069817a0012033c0bb0009019605c800480c702dc0024061816a001202bc0b30009013e03e8000809b01cc002403380e20012018c06f000900be0368004805b01ac002402b80d20012014c0670009009e0328004804b0184002402380560002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf22274c30f02ee09e2272c15b0116020a0b1c15d09aa05b40b1440996e22194204440182b60324053808283ff2c940ff43d582b610021e8c2a502e20f541e8440382b2100a0c4c15d037e06240b1400980122d7217cc00105f10b560ad831885632d0c5a282b116e507860ad82d4825f07845b8403196ea0c44149402796de00c4013812e89c728cc6148a3a86032dd417e8bcf060106a60b085470306083c0b981a8825304a4096413f827e2de2063c15f018d13864658b7289bf23345b94007800e255226ec82d16e111ee23d8b7689b700044af417f82fe196226bca0916f113465058b78899b279c5bb437780020dda265c9e916ed13260ae816288f311e45bb447d88fa2dda0b2c1650999131e0ad8082898b056401a43ab800a0eaa261c1610351059e0b385c8840b08145b84075800601d20fdc1fb16e1080e1018b70898305743d7429985322dca14dc29b16e50a5e14b8b7286d3001c1b4429d853a2dca25fc82916e112f64158b70896b20945b844b382fe2d62258ca0716f1129e5008b78894300245ae449f96162dea24ecb1316f5126e5878b7a89332c345bd4127824e2dba092c12516dd125e1808b7486070c0c5ba44858f0e2dba236c15b0da1082e3c08b6e83eb1e145b741a396e21fa456e8828819f082c0678d4b021e35046a18d4d0f2e2dbc6968d311a36068c68080db1a05060668087331a05033e23681f51a5a34ac0c081f51a5611b406781a31a3a34140f9840f036207bc0e0843f03da325c5cd8c988303345c68d81810345033e68080cf1a050c1e11b8341060d0dc679783711e6107f60fe8b7089070edc1dc8148890328c46258a3688ff37144348dc688e7136c0a444718012193c331412b82562dba21fc43f195507d60fa8d3485f70bec7f9446f85f63fc2236c1f51a6d06c60d88cd6881f103c67343cb854e0a940aa838307960fa2235cfcd0b7a3f3a234c277178609ea231c175010a09e2230cedd084a3b7a22dce1511ba385a22bcf2f142e3cc2229ce1511c2385a228c0a716f211265338b6e888f293c1c58a33132a052a222c871045a055c00281548887394c0cd8e50886b388c7128e151c2e38245f18e00878f231c5b9434d87d22e641f24345870e11ea159cb73053a0a5429d8063077d07fe5938b2b16ee0e1c28841f795de0f1c56041f1870e188428841c99426283c5c341af8706151428a41a796ea06e41878302833f2dcc37b82b2833b1fbc3fb814a83372dd41a2834d16e625345b74199891e285c5bb419182b21a52083c8030ff6052a081cedd086a3b7a005c199088606440ce81a11ae6067c0fb81f10016066c0d381af1aa635046aa8d010392040c6818d430e723352081ccdb19de041c6818d011a8635046718ce502061dbc5b7410799fa33ac67d8d111a46041c69c41f183e2342c0ff810f1a3d07de0ff810f03ee348c69d800b1aa9110e0ca8d9c833336c46d784431b3e06646d04443834235bc11f8251044306546cd41a18442110c0fa8d3b034207dc69244439aa207d469a8d2b1a5a353c6a18bbb1a8107d60d08d211a3e07240d1c1971a0d06860cb81f11a19065e0fa8443088a06840d1843f032d11160d88cd88887103c674443f887e2dbc65486b9194d10fe653805f195110ee72f80071cc110ce74c80051d3510c675389a71d510dce7b083731ebd10be7e185a31f890bee17d8b7a885b403c0bf901083f3405c004901883ef07c468881f9081e069c67641f183ee10b40d881f0885b103c6754195832a2dd2214ce8d072a3a2a14ac29516e5109e26782b688332dec1798b0a881f338c0548ce4881b35046a187a30f42055a205cb7b164a222458844098d4220b2202cac718a22b0a201c7110d321a52200c6db0da10ff61178b8487f3111421d8154874b2dcc0c283a487ef2c2c5bd429f853e2dca1facac318722b221f6c26502aa014c16743dd94fe2a040a543d9904e2dc20c9c19316e90f2e15182a50552055421b83cb17090f5e1f4802f0a32144405b807d02a90f565d4827887a30a940b8827a879f09f40aa804102010f3630c82a904ed0f2e2c4843907d10f2611d8082878f266c4d0814a8783163c26c8510877f15142a38154877b034406981488777105c20d8b9f063e2dba1d4c26507c50e9e4f28b76874b0a9414e4077852a0a6c03b83a3854e05521d0cadd15be0e1c1f0439f84ea2e8c13c439d8a8e05cc28b439b94be29ac5c343998f4a1e9c5c3439790fa22045c34393931e052a1c5c98f14650de638a8a3c86eb1c6c51942fb9fda3fbc17d8b2916ed0dce5348b7886e3288450e815686df26445448ac286db1bcc0e9436b940a2de21b3cdcb1bc10d9670a82ab1c2d0d8e4b389ea86c325b40ab412d825a2dba1afc9ed16ed0d7636982d485fb0bf45ba435b8c2e09e21accb6f068e04ba1abcb71107a210c41343559fae059c7ec435397b60bf21a4cb6f068204ba19ec34f025d0cd60978b6e834b055c4b689ec82532dbc5d58128815302a40d28b6e86633bfc78a432f9ed605947b6432d95de2b2a190cff906410cae5b7834702510c8e2db841482f705ec801432182f6400218fca7516f10c7618e878685ff2dd417f8bd905ad0c7660a878882772dc4413813b10490c6638786d0862b218c4338b86860b059c182430b9f4615247d243058b0e15042d485c885f7)) (q (ReplayFast.packedGroup 6 0x434105463396f62d0c24d46318dc60e9a317cc1906bd0b5637882d485ff2dd40e2834705fd18b65b88ae30f860b9a0cec5a10b462dc40ce8ac48c472dc43f486228bcf052c08387c70bcd0dde1c88376895712ac52c8b768c5302e424a815485eb2dbc37b82f48c4f02040aa41e390c21f2c0f1442b88560552041c0a70105188e5b888610f7a04bc60984dc8c3321840ab461390c62162308c96309b517ee04b85fa8c1f3e5c7d441c19c2a239470b41979e1a3c8c79b410f832e043c0e0460d9dce182e75e8ed08c13371443c8dc6842f371410b8dc68c0f177c1ec45e783a6179a302c637093514de29b8bef0a75180e47381568bb3176425f4601844209422ffcdc510e2371a2fecdeb1be517ee0bb82728bf32a242fa45f79c2a239c70b43c782ee145a098c4df02620f1a08fc35f023e0e9a2fac96709b517ce19b834b0ba917c6126824f029117be1208243029117b65ba8317035a0b622f5cdc510d6371a2e5c5cb16f117562a185d48bd30c6c1868b848bcb17945b7421f843e059a2f3c14b0f6613022f2c3470249178e7938f3a8bc339ec1c48e7c8b97172c14084b08b972de460f86ef0b95177e5688adb170d17760ce8ac28bb7068c2eccc2b07b1175e0cc81548bab15045c245d386822dba2e8c7e30fce052a2e7cdf31c1104fe56e8b7082432de45b786f7096204fc09084848b9b15042d7853a8b972de4140815712ea13422e4c6d908d9171e5ba82d7179a125a0d2cb77050a0a0437081a48b8b1bcc23645c38d3606422e0c1b5029116fe34f81908b67135426981488b5b2a345bd41ab82d606ac26445a995de2b022d2c3e317d60f9a26cc96909b511ce311849a86a31364239433986720d445c2459d82ee16841c381f117fa143a0fdcb710b4205dc0fd8bcb03f9083e107821302a9166e04b847a8b330e1c2d083e08b232dc4192816b03f916265bd8b2314fa12622c3ca85150e052a2c0c9a51461149652584ab16ed14267c28f9884af3dec7ab82568a0f3ccc7a245059e123c92281cf091e3d14067718ef683df07bc766443b9d723b32218c43b086113fe70d8e3089f3386c71b44f1885a3812277cdef1c0913b66f78e0a848b09146f04195832a36f2221cda51b7910ce0ca8db6885336946db425584aa142479a42558456141c790422b84561414785422b8456140c77c422b8456110c772422b83de10cc76741ef885207bc11582551d0510a62148eba83df13b40f785011c9113b622284ff1c65111621784f91c3910be21684f11c0d10b621684ef1be10bde431886505ed10b612284ed1bc5091611382451b99089e0ca82271b71065610081951b4d00d6007800d02b2016415e80348107056c068808d049e020a1aec86b044a111218cc6d902b62254379831886ab056c373835c846b170411a42cb8ca60b2a0cbc1970a4907060cb8d31038210bc6a44201832e08042168d3285f70d5417d452186aa148228ec51d0a4115f67d08fb28af33e7c7d945759f423ec22b8cf9f1f61159e7c08f908acb3e047c745639e9e096a2adcf2d1e8115667958f408aaf3cb479f45559e563cfa2a9ceff1e2d154676c8eee8a9f3b6c777454d9db63bc22a5c24b1d89075671e81d48a9338fc0ea453f9c26389a298ce111c4d14be7098e288a5337a46fd400b80163762293c00b1bad14966988200832f14940cb8d088a4b341468e41f9a00e07e2128d00503f108fe803900a8443401480540cf819e37020f6c0cf1b7d002e067800b1b8506860f68da8819f14941108251047e033c0d08d708a4b07b46d6452383da36aa0fcd00903f105ee7fd817a85f73fac17d45219fd20bea237cfe708dd147e7f2846e86ab3f041aa451d9f7e0d5221fcfbd087d103e7dd843e86e73edc207425b9eba096a12ccf5b04b10cbe7ac832f06e63d92197c32f1ee1142678e85079e0e141677a85039dc2110e765843388523ada125ce89049509267438248847b3a1411e44319d0208aa214c255086210cc73f84291d1d10ce2198e9c886310c475541d59c9e0752104ce4d041107ce72581f28877391c0f742558a02095421d8e450886395221dc43b1cc5140671784ff9c3213e670184f19bda13be6ef84ed9b9209166da8227832a368a100cd47038106562178195048a089c6b48d45040106560ca8d94885f34bc216cd051a3106c664c81b084bf325c0d841f984be07e4216901483f307e480e425f84be10bc2169012885f07e480d435586aa3f542178fca86ab0d547ef443f887e3f4c2178fc8887f0d547ee440f881e3f442178fc6881f0d547ed425b84b60dcc7b4425b865e3dd212cc25906e63d9a12cc32f1ee5095e12b83731ec5095e1978f6e8497092c12b84291d2d095e2198ea4849710c475942498492092c2148e94849710cc751424988623ac211ec23d049210a4749424988663a8211ec4311d5d08ae115823d08523a4211ec4331d3d08ae2188eac83ab075411584431cb908ae21d8e6a8413096c10484431cb5082621d8e6883e709640f984431cb107ce21d8e6683df095c0f784431cad07be21d8e6483db07b412580cf1ada08f20f6c1951b3107060e08249045608246b541c1832a365a0d8c1f3081e06c40f781c103da10fa25dcf551ea612ec7a984ab1ea912ee5258b76863f0c7c25d8b6e89d71894587407780ee2dca1e4c15b014e) (q (ReplayFast.packedGroup 6 0x8f20f6c1ed1ba51a4e0678dd48acf1a4c2b3424b8d263e32124c2490bc2092c763478184923b0a3bfc2491d8109667a68258839f1a9c0e7471781b61c5c5b7473396f22d2431b8b728dbb036c3998b6e864f0c9c4978b7087bb03bc1ee419d8b1a0672359c6dd0b89166e5bb86210b35002657680088d032d0c5b986370d0116fe3f385be8cc319845bd4651864a19422fcc9910bf1100e359840285af0b5c5ba467b8cf62dda221c52308851dde36d81e18dea07823baca490e2a28da095cb6f014a04aa381c8870e051d2e3a58b728ee722544498771934a268c0a5476f964e126a3b6cb4304dd1dae5918b7a8ed33d2c12c47678c6e1272156cb7b15160ab23b2c05b09891d76189830917091d6e5bd89a50eb3074c24f47538ea62dea3abca7d164612723a9cb270ea32224319474f8d4a1a9c1f0474d90ca216a3a5c34104dd1d2659984b28e8b0c4413b47038dba1c0a3a0ca49146d1cfe06b80d902911cf623585648e73048414c4737844e09141b382171b651c9e3938b7908ae2dda39aca49146d1cc65b7812b173e0cd202bc05700c609da34acf37065f1a547a3832e872f37141cb8dc686572dbc02e832a80d701ac038827680cf019c03682768e5f007400a8b73068201da30cc8650c311cae2928a4916ee0e1c23c47279e5e125479847259a8635040a0866d16dd1c8e4ce8a6d14611c8659884b28e3b267431843dd87ba25ac26d47199dba2fdc76f45078a0e095a1c9c99507251c4e5248a3c840b2dc41028b9d0405138626f8c2f09c11c462a381850a6d1c3e0a589a314611c3638d86d9110e1c0a0a9c1b3036e05220a7c5d5029e054c1df40b5816a0552385c27300d209e2384cb731bfe116c383ce091c3d1b0e39286c283cb079461282d28e0b084c10346319476309451843a3964e18c2098c1d31346136a004c94f0011048615283a2816314cc058853a821b2dcc086813102411c0e37a846c88a7385470b845311d22e1a1bbc37b075a0dda37ec1cd001a0ed401d86fc8e0300ec1f046ff8c420e1421344359c4a10d46ff8e0885af0c0c5d882d68903299c240431d863a2dba37ec149077a131237dc6b503231f9c34c81908df307042fb81568de3292451944038fce100a376c3e517d20f8a375c58d07510f2e2c683ca868b1494524834516ed1ba62528b848dcf149451b46e58d263e2a36fc6df02ad049e0928baf024d1b8605484a68dab2d0c58a46d3870a055232cc31f14ce19645b746d180a604a21e5c5a500820f2a367ca3703d60eea1d4c3af07510d8e5bb8a4506c51b360b7827287af0e1c1eb46cb950a136214ccb73053a2eac14c46c980ba2dba363c16b0d8b0c9413946c3949e28ca26cc98f09b11aee25486ba8d8301041f1412d815204b235fc41500a62dba35ec1730a8e146a030c1dd00c204922e2c7290b8908b631b849a844b37146e38225045a055235dc3870b1a0f82357ca4f14691aae139807b04ed1aa61c083e8826f04dc09c8b848d3f16340f8469d8a8a1a6e1c1850e8c8f01b403382708c5f2dc40bb803d036e07f22b1c3df17e60f9a266c525063e28ea25dcb770c5e1332235c4bb0ac5095e32384bb04ad0dce2358372865f12ec197452384be148a218c5e1086108f62f0823c888b097c0d884451c6d09262f082488a9717842a541ed84be07b20d0c25f034106560d8825f0329033e12f80ce845706c42f0825f04563c7a0f7c1b104be17840f744f184be06c4278442f84be06c421744338362097c21946978362097c2228e30848b097c0d88244844f097c0d882268403097c0d88200821f097c0d8810e885b097c0d8842d1c1514a600585288a3b11ac28e42fb88d60bea290c46b0a4110fe235843e881f11ac20745678c8e159a2b2c6470ac9096625d825884b712ec7a8825a8d2b191c7be46938c8e3dfa348ca5b09651a3e0c584c88d1b2dd41a080308d1715b42d18ac48d131ca4518468782aa0efc1c285128d0b07f401682028d0706fc0e181488d03063414e467f900a07da33ec3651c4519de5b884090d42219433b467b899a3114265467996e2137433bcc2d07b107ee5b88045064a07ea318ca490c6119d601d85a48ce738541628e168ce3108c02083e68cdf2ddc04b862108f10c065ba8311060119b66a187971a8119ae19f83028cd32dc434c89250969199e5ba8341019a125a332c1b104be089c23f83668cc7292438f8a328cc329f424e465f96ea0c5c0dc82c68cbb107c2108b848cb7298c51e4659854e0a941f6865784ca0e3c20d4099812e02641d34655948a28ca329c091054e09ea328c1770ca117ee31085fa8ca301142d0820684a722245b98253067e0b1a326c4611dd519162308ee68c8705ec28f83210c8917764c3898d0295149e56e85dc8017097c293864d1b66192c321800a8c9b07b4005464b842e367a323cf770b5a3de212fcd6502f2359a0d8c64703621a9c12f464796e2097c02481b08c8b40340fc46438342033a320c7290de211b22f6cb75019a0d1c2f64039819a06dc01c463f837218f62d885848b7f1cb435985be8c7711fc6d0414382ee07f209ec143027a135a31cc1c5038e2b0a08ac14b020e1cb4359819082170454085814a81ab035451945db8e521cb40a5448596e221943f485da8073016401c84c484171ed425a410982160424105410d890a) (ReplayFast.packedGroup 6 0x3c8a374c6e90abd21ee44386408d1b2dd4066868c875710741d5429797ae0a5a2aec55d1f4921e613a8bbd04ed21de1b38df490eb1d345624871846e13a2437c36709dd21ae237832090cf3b9c41dc8411e19191632288408df3202400286f889cf37146e3822502be139a384cdf50e1118be5b8830f0c5d1c266ff87091c1220ea432cf230d29218671a81f290bb055413283aa90b70d9c6fa8e08810f021c26348598086108c1f24643881e190a42bcb7b0f760a8205ec0bd1709215630688408abf0fa45ce83e68abb15742af8154806b00ec01a4307819a0c44183485396662cbc5c341ef83de1184280485188761402391c0cd0dba1c8c5b74127824e2dba427c31509b9212e0e983f6909302940aa460796e20c5430348478ee21bc2422cb19093513063e684c082772dc43528add02751e4e5b887e915ae1e4a350cb7110ca1a841ec48219b662082306cec91d6a118430648438dea1e7a410c4331041209621f86428c030bec237860090430d9c31d80da8c8b3b2475f8ed10c890b5636d82d48f1f1e3c14244e790d621c40ab416b82d6139a31bc6370939202670a82c51c2d130e3b88a671479012e0c284c2806f00dc02545c39326200c2e14775910e0b5239bc33717091a4e6a0872500560552300c17b0642180228fc51f06411786524825f8e2a299c51c425794ce1dd212ac8211011036e41080db0e6d06c677980db10421a4c12b85e10362097c12a8f448ccb208406d86648a033bcc280444581b6208422245539de6154a198cef30661065606d819484573bcc06d88210d2608aa0f7c0db104207ba278c0db104213c2217c0db104210ba219c0db08651a5e06d88210d2d091606d88210489089e06d8226821f036c087436790420d9a216c82101b610b2294c8210a51002e410800b1bd237f20bdc82502f50c86412832090833bcc77d483f9042379a264c8211bc913167798efc816f0fa401780b70241012e02584c4807b00f401a417d82fa1322321c8250a42190a41ec3651bfd20ee7108deb09dd1f963f28b23012e2dda41ac5a307bd13e627c81f282db2dc4022816c90632fc41ef416d96e205b4416c5a103f920ae0b787e681732b5453e8ac2816b02e4042815480df01bc01980b4905316841ef476f8ede2dea413c1770fcd1c6638c8ec8904b3fd43998ff6886b383c21a42c5858a0b040aa482396ee292426548219bb6091c6ee467d96e63804706867c848f091c5ba481f8a322f0c28a481d824211a240dc09108d1206602184230dd9205e3728f9a902b26644cf814a901f01241f0470189521c022e0c4a9101d06f60de85c084f70f4413d46eb89fe10c2353c15500821baa024c6a700922dc2408c38707d1203e02083ea8df71c7c4cf86fa84f704840aa809504f5202e1c3850e9013036c23f8b71044a1c9439b465f8682033432f44db89b6052a14fc0db16de34ac33682268403048414f41818402036e6808d030302036c5b7442b9bea382421548078efe3b521e3c58f078d20064c8899702950aee13282bb0cb90806100810f0cda34b22dfc9950b7d1ffe310858f02ee1fbc1a885168ffb0e241c3818a805700ac01983e48d6b0e0c0d78bc30a31170e35a85c28ff705541c282b68b871c7c2e143f99dba0fe476f47f983e6387c71a47f38bb61c8a149cb75061e0a4a34dc7f3093d0e8e5b8830f02ee13a434282030e1601fc1df869b02a9062e1d18b7682c7062c0b141f38d2607ca218c6930861082634982088a931a4c2a441d58d2607520f7c69303dd1fde31081770a1e2ff428847f59686222424f47f3987e12723f8c62509391ee652783750f7228ca150c2a116f517965b7805d0bc91fbe0bb830f0bde023c13947ed82ea151c28b47eb88ae3c6a2fece23086a116c2fe47e78c4209ca3f2c625164a09ca3a6c5a3151e16b428846b18d621d323f1cdc510fe371a215c3651c3d040e76e8edf020610aa3f0cb19163e0a423efc6b110ca2162142c28516ed1f76431886705211f6e00281568fb3024408047d7819a2dba3eac2a504f11b7e03e8518850b1b7c142478f96ee28443c747d390c212fa036c06d05351cbe052872e8fa30aa41518b848f9f029439847b1934a1ec23e5c993148a138a0efc89503bd1f265b982a5030a0a623e3c41b173e105a3e2c9f306bd1f065678ae915951eee4498895029510462dd805d08211ee638f81d28f6712bc3744655932619522e9c5d30b8d0b4e4ce82d28f631cb43c445618b7a158456347af96f629f429f46939c860c9c72040cf8d26033c3d68dba819f033c6e947ad9b8a371c5ea8db289cf08e4273868e8f572f5c13847a98b1a0df41f0479f8db611b2063c1550242025402bc06700d6015c063479d959230d4560479b9e4e3e6c79d87690dc91e666d0844316e2373c6e882171b6610a21a9cb7506a60b623cbc96709b51e5657782ee8f272dc443087bf09791ae613c870b00fe099202fc6b900be2dba3c7c96f09750bd65b78a7105e91e2e13c8ba904f51e265338a308f0f38541608e168c3f187c0bf478593462694179430396ea0bf45da8302868b023c1a2453f96461962297c53f0a5e385470b8e0d1c022f8c6ff4783934a2b0a32ccb7b0932310c24e418982de06222b3cb6f1a560604087456594c61962235c46b0acd096e12d8566847b096c2b241f383e6)))) (q (q (ReplayFast.packedGroup 6 0x187a457c385115d06a615281a88f5705dc31087ab104d07e62678155077e0e140fc45d79e621c9c2eb4627861e2064063459b8d0a189a0a8cb77070e166a0a7c06b079d05360a78151029a0efa49ec37f0a2524ee56b804516e1104e2dd805d08261042100c20116e5016e0a4868300b60832408c58d102113e67f084f890f3025443c43d1846e0c3c1e84939863e18c2484cad507e922066d98b711b3e11fc4404641896224241b544f19432287c5c341c189e20704375422b91421902056c0ad083a0d320d8c22b0a0e06c422b8f04925724ac0aa4937850213423cac15507060ada05fc1d315ba1e5205ec0bf017924ce33982248dc31b8419a49319e720cba21cc7c907d90aee15282a7057610e4220815492031f24464c15504ca0e3c3e34885813624021e0c1770781104e5f884128ecb1a0c3b246af9be619f470785fc88fb264c357406980e201a423e442d8e2a2322025c1550242012a0dbc1810a4636ec4488df5085a06dc0f9467b8d4a2b8c417411d95ae2b0a08cc119023a19ea3cbc42f0f2d10c67008430824b2dbc0538124907b022c3624667899e0efc1e344bb96f2299c25d4225844a11fc5b84379949e0de20a1c14316e115f65ba8311046e199a27ccf930af907ce0c085231b7622442148367110a37ac21781f3107a13e2497c60f087d24ae1df838f0a7924a60ba85470a2512fe0bc8177097d24861cf80568d8b05dc362491d8d4a0f6236fc6df0a21246e0ba82c104e124660c68b72922f2dec24c849d048e1a0248ac26d0529244e4e782da922318ac14e490f87220ac2486c3310aa91a5e5708696921710841a642b9883a108c15c4563841e083215fc45d0ac50ae615f82b892130e541dd4907871e09f2482c38f02a9240e334814a9203048413a40578242015c0aa48ff80aa105210cc21917091d5e3ab8b7a80fb01f4138460f9f260c2c30742bf85860afc0aa41838306083202bc09100ad23f637984a691f7063414a47079be61c1c43048f9888611fc44848f7872a129a3e7cb6f02661f3a47ac1830a8e14da1cfc2a5073d02b605680b30f8d0e7e0ba839e91e7387c10442c591ca1f6c16248f18b5a2b0246dc77f11b523be385815491c7060447144df8dee137a476c06b02a923ae77584c491d31bac22d843689e310dc278845b0dd5238e221889090eb21d456048e18bee237e339864289771bdc258428589760a122c8c04503661642451cec908c2228a250ca65168e252425044bb92da12ea401cac9158a200c0e94143864a050a0a3cb6f1a5a051a0fcc58f02ee188428d417b82f607e2456c4b118920daa3cbc4f9115a07ca12ccf3704b107060e0840c8db71e0476a42559e720962128c4a50fa1051e6ff8b731bd636cc6d08d17030210a40a341b59a860e646a0416b836a05aa0a3c25509de051a110c22104a10e9e36d83a6828f1bac0e086730f2e350c6a0840d028e001440448dd821e10a246dced511b33bac3ba48d79e32140a335cb75035a19aa469c10f0d6f095c69642f596de1adc4a382f4917700dc0a44099813209ca44ec05300e922166f58df309da22723f7c9770bf110f67948f3a845337141148dc686433ea419044379bd610bc375883d08610aee3e8843d086d0ae615d82b90cb901de00e80a500ed1e5e6d08b710dd610c42fb8643910a37122bec24b1f360c2c7d6857d0c851b563c286d48dfb1cfc12b8b6e8aa7004c00687ee87bb03ac1ee4549931e1e5a098c0eb01de04c20c4c4d504820622007c011001e1bf2124c549049107560ea82488a9715242a5423f83aa152a0bdc17b047d08860bd8220898b13142a9483f898a3c4a3bac4c51e2107b60f6883e819f033c41f42099c760822264cdd1099104563b881148bcf1eec2f3470991762dea364ca63063e299c36484148a7f14fc5bd46ff94ce2de22b0c01d00321bfa065c6d90ee900d606580348857168c2b041cf82f2073a0dbc42b0e1102d603880b4807b06dc01e46d196de04d436848d1814e0522467c08b04e51c8604584008a03014c0a381dc887710ec2808f0e87933cec78c8f268143023c1e440878142021a34bca570e4110c634b84308abb15747d148cd852a018c14e48b19c3e13e2215c8b1085510de21b8120888b3c6479141f3888a07ca465c06104c923265338a36918f1c6c38f814a8e3b298c38e48c586ce13b2461ca45132628ea45dcb1f09390de64c98a6706f122d653385db146d180620783730c01130e524871509850c76379831c8f331e64264416d96e20c5c0d9816c916322b470f469195b224a4348483b9e461836306883a8acf159c0c085ed1a2d11be6a181471a810c8617d837302f611bc11f832103f122be28c8bbf0a2500f606c803c915b116c70044ff89fe10c2455c15305f904961a78124914b2674447488d84963e6a27fc86f09fd095668b8da1111a0d9c002825490a33ad4764846110a1228e768884085270d04149489d8e120d9470f489b948a264c519482d96e20114416415182a2053a44cc5a3103d225e71c82089123373c264488f958a314c560488d9a2e36845b8836701b617ac206488b8366058a354c41d0d51221e5bd8a7d0a7d22161ae8dc690833b9c420488396f62c9c44a8498880f1b7432a43fb87f6101c1a64437886e1f42440c42906cd1ba632e86e890ff1c6c378487d9e1a) (q (ReplayFast.packedGroup 6 0x37e429742119bf238342fe418791a6148c067800b1b3e0c5c6d089d91c5a08fc4e8852f1bee37e46f588ab06ca08dc0d6833f0a6227841638e01074206b411b8317067e0b1c06886dd0cd6193c3248b7b11120d440c383bd12b60f044a8865106fa185c5bb82150422195437443a196f61b744448b6f1b3e267c1d0870310f62ddc45c8621093229f42ce499f81d2039c0758b7891a7367c08784c71a5a2de4469899f0b322dda4f0ce2d047e277606689d1068200c21d0cb7b1b3e01146d081d3136627745bb89a309520e841fa49dd83a613024ecc3b113b238b411f8523019e002c006852f1bf21e64455801116e927661d889d9021e34ac01c8b7493b32dc46cf81a113b2033c00583b1001a14bc6fc88ab00222dd24ecc23f1c5927466ff8b73001614c4297845b1bd637da474c4cf0a9d1c06212841a886310bc218458597fe1c041a841bd8b1e06f42c246e183ba0c7c370443191d210c2380c3870e0127365b7805d0249272e5bb84a9070e11ea4e4c49508f1271e00e801506220484048823708d11ace3dd86b293872dbc06683410f9d270655d831a937f2dbc06686d09373011c02284b4894f1bdc53384a693672dec0e982a08fcf091c11b863316e500ce04b87e6805300a4019812886932dbc066827d069113060a587b509811c0e3818b78935f255c3f186f882a32ddc25481508f9b0df4288419f96e6251c3e6819e85ab228416a437394ba0dca2b3c0cf03da06842918db30ace367a18ec31d16dd058e2f8816302910f3604b83cc8fbf2d0c179849e8d631f7c61786b0935b0e1c2c684cf0dbe0adc13285c091cb23941558b7288e30d042d884b90c6a11c24d0cb7115ae06ea4cfca6708f9266e76484610aa126661c1815489cb17bc27244df9686137a48ac73316862452422c1ad0599204e59d88448fb304cc3ec480d9026203456149978f0a1d6c5a18b78915736cc23f87f08d131abc44b46658e66127a197c30f1155065e1978855032d09e6536868882e3293c1ba407b96e205c403d827888cf1994277446588ce1194139456b934e168c2b583f49287250c2eb44f189e23cba2a7c38f0a8a14f22a6c54d0a9e1c6476a498f830210a23f8cdbb1121131e08787151a590e7e04b82770fe10d0e310839e81670234263406f80de09f4059847886670ccc1a18b84845f08bc4348b708c7b08dc1888496822b2bbc4ce8ac482130ebc31e40eb81d62dbc4a3811514ce04224b2c97312ca136a452caef114924767068e2292132b7448e48ff88de1be2451c993146521ae4c9890884072b5410148319b8a371c4368873170d1b6636c822a8d831b0409046b98a4a28da326ca49146d0dce5218a368427121c1c08478840724ec2d186b880ff0154109820c80f701ec03f820285f73b243c08ed50a9a193419887751e4e156c39e85711e761da43728f9b1f5a103c17d822110d60dcc7d48f971f0e0cbc79b88a31e451cbe3978b7288230e4420846b99062263a0d5c6250d71061e0c381aa8beb09942dd88ff0be9016e107805a932b09941c78416932318943854975883a25d24c7c5a312760f824c6cae9159a2b1a081cec902061542451cebd11451c1653387050e1d256e4ad8b7a9147228c78644f189e23cc24c5c41d0846031a342c1770d091f560ba87d4905b2dc40bb882c930f2c6c59c849a930b074c560463d8b1a18f24c1c9930d85260638e8b7892ff08745c2497d80e211e21f3c5a30b1a2b1a016c02d07cd146e0ba851a92f7189424c4599895201142cc449196ee1854248847892f30efc28d47058db21712021c0430e092066385859a82fb2dcc0c682b282d305a40be468f82de1a3a2e8c595075e206205cc993017113062e884c092eb0e041f343c186fa0f024b8c53b0e66127a2c9c4ad0b25258e00e801f075e09941c785b10f8d25860bc817705cd257e0ac85ee8c5b2dc4352862c8ddf1bbc50a8a0c8023034c01d80108637268c4d2885682ff0c6c0bf495d829625dc26d495b94fa256a456c8ad16f117665b887e90c3217622c3cb7b0b0e256e592849892b3074c5bd48e78e6611ca32bc385033211e22fac65702a90cb64ce832c8bbb17742fa468196f21a042534297852e0a5246bc247093d22be5ba83110bde0b1a410c32f11ae3ce2084c6f70211203e3f2849c8f2f1b74163476596ea15f45e8868c88172dec53e840a86c305541df88ae82332ddc1af811906c11c861a7805d041917ee19285fa8ccb06044104653846e0c4432940db8cca036c5b846278fda2fac49444eb86ca17dc5b943d189d62dea14cc3af101d0a161e8862683db07b46e280cf034236846cf8bd31b8d08c65b88869046108ce5b88869046502fe4c580be83e71e5c0f9424596ee295414241b7848a06da008c0110ec906165b981850532021429b44e189c22dca34bc92d0d2d0b1647382c4847708ec390469196421a422ebc5d71e5d23e647c879892af006400a82249017007c00d822483ff189459381ff16ee2ff4405459b8a2e166c101495595ba1fa4562495394fa24224a8c17712a12516021894492a316840f8494f8b1a00ba4a6c4571e0a140a4a5cae1163a12ca4a2c4230b49250e0b08370910316f45634821904222024a0c8390cf112ce49684b2927f0c9c24b48258c420dfc1e0461f9f523f84412453d8a7a2f2429c45938b26) (ReplayFast.packedGroup 6 0x14c2294c5290a6114be276852e8017002c297451d9fc21472290cfe10a41147e7f0851e828b28c40a28a3288db026c23640738a8e144c039853687970f2c5b944ad924a19ea0f9c71b0b9103ae07380e901d50426267810881df03bc0f941ff964a07fa14dc64909590a5e14b8b7284730a6c5b940db8886036a008c4d504710036006801088870604221453b91ee14ea2a1c90916e10ce60c685370a8616ec2e6841f08460ce40be405196de04d402886e08f373eb478c879a912316ec4b84195832a224248ac3310aad22e62d088b891ef1ccc47b853c8fc72ddc254838707d6099432e80930921073e43481ce8fb7134c2d985f11229162e27788b0895b162c30d84ad02fd13fe6ff84fe8c1318243f187da8e333af4381c6d90e321c0a3d1cd430f46350246ace1711ca38521fcc015002e0fe2414c34716e91f6e3ed82248b33011425483870b322fc44144137826e1b82003c8d5000d158e466856293b334ac08749d1964e27ba4d6c8c50d450dae6dd836a933f185428748d39c02234c5b9402d809a00b2468c8d108b623ca468c8770f310cd64688334932f3c1446c497f90821c0a4b8c8f51255259636d88d692bb3af447c48fd9e5e3cc44a18493091625fa469c87711a523ee43b88c491f31a6c3ba48db88c2236a33dc7c30cf501de5b9801500ed0d3e5b9834f11f503f607c80fd08d123a61df84c891c72dcc700836509fd235e23088d88e0f0d9438348d39c121a8e1b287f8890b1a8c242406d96de2dcc052806c839b07345ba48b9870e0faa45bc5b111d1156e75f8ec90c8a3b4478687031e52156c11e8f3b1e7a115c78d8f228ff71fb43fd48ad8bfa37ac35746899d7a1a2243dcb7115ba1a82036c06d0e61021638a848080fb021403e487989de21bc3928642810f035c121808690c32dd41638bd1092d21265b9884904011eb64758719098907c60c088ab1b4105be0a485b302de07c2153c2a710f11e066d987808eeb23643ba87198e323b4239cc121040202a4340433d9e06277c78240c996de029c02e827d01920cf2342c011029114b65b8830f0d09058e20e8162874f0e9c5bb43e5883a0e0c1f2439996320e6212fca4f04bd14ae52584e287970e3c296852b0e710aee15d83ca8993133c40f41818302224426487ad131d0e761ce8794887710ec7914845918a1fe4335883f86ca145a192c1a10dd2148c6cf8d2b1a2e0c942be436b9122192c087433b96f20a041b542af8cae19f214dc33b055e029414d48138cba1f1a3efc98f10dd1e7e38d879e8a2f37fc437435b970a1f441ad45138a2e2fac289479996e638041b28e0911e51e5e0c68970821f043c44884c90f5a23723c0c6e91b7613244558da111b91dfe5b88d9f08fe238a108c5290421130627686570a5e19f426041958dd206523baceed0ee91c0e776883e898b3bb426246d99dd620fa2a6c7810a991a6e3c08ed68d1f1dfc2a646898efe3b5a104ce21041119ae710886083db07b46fb465b83da37e2005c1ed0015033e0678df68caf033c6fc44ed819e002a06dc0db09d913be06d84ee8887036c6fa41818302110a291c1810a45043e08784428c830ebc4d6463d92ca052a316c7df16f50cbe1978b748bdb195c5bb45dd902a25720f9c0f30bb906de0db81f28b7f22b432044a7894e2de22c9c81316f515f64228b748acf18f45ba423984721a3a194c3290b25131e123879680230ec400843b58d362dea01bc0d9076a073401b44b395b62944259442996f2299c47e43678b5a235a16cc9890cb50856312860481732dd40658eb501722dbc4c98a4f09c50846297842882cf22dc17340b981963ad44c987b9017101e603c8166817302e40658eb5042209a4263821506ce03340e283470bda0b64193862c86cf22ac05c80cb1d6a09a40d085231b3e06e41b342158ace38b410a8df903aa225c2be85fc898f032c75a80b904d208445928bd10cb21a345b944c1912e0752214c68903a909a63f4826195ba076a108c0b901963ad4134836704d21a345b988891bfe38b418880b9019a148c06789dd03aa225c10888f91156367c1668261054216745bb4367821e34b43468b731112131c36c85bf149e0e2c26042698172064c71680cb1d6a09a43b281b906ce07145ba436797a22dcc6ff8d9f0ace06844e888ab03aa084444b426995ba076e4c98ac28173032c75a80b90f32043c696837916f106be2d68a7d035d02e67168da10342033c5b880cd01963ad410a8df903aa225c2fe87030cd60d0401881ad1b660d9c3b280cd068200c440288891b8a075c0ed80b903fe09a42d6849884d325440d78b7709ce2914371826886cf0d9c214810f1a5a0de45bc47039bf219f236cc10f0db234b2374c10f0a4519ae6fc8df50869032e0658b748ca32dcc7008365123917f65b98dff08b624721d0c133012604020c3c391082d058e1c1834c8197058c0d080cf001638b411f8215074214bc47c8df71bd6043c6968187021e34b406585fc830f061c31845fd932e2dea0c3ca6716f1058e4ec8d9f1b420c5c0c389a7075a38b411f85fd042a27442f881631c5a08fc4ec89d10be208546cf83171b42033442288ab0a46043c2638a311a5a299c5bc41639a56043c29188ab035a0cfc16380d102c517f60678523021e131c696878916f10e867008b7300160d9429842158016))) (q (ReplayFast.packedGroup 6 0xd4205fc6fb131205c405f41df8df6293c05f871b05b1071e78c864a80a3155c02841bf8dea13820c3cdeb0dd623fc2184051847a0964028417d9e32156479185c90dc904de6ff8e0916e61fe44708844823b148c0f841038fea2dea03fcb7b1686126a02dc65b0cf900365ba8103067e00340d68b7b00b62c9c09b8a8916f201fc4e187b1023901fe2d685bb0a9e063403f8b791122060c116805d112a14ec5b7413796f6016c5ba8103067e003418b81ad06360a8412984c7019a28c45b78a6716f10476359853a80b7040c5ba805b138600345bb859906f22de202dc00d16ee16644c9810316ea06b45bd805b0b5a2a24545818d0b762de42a785db041e1c845b7405b801a2ddc2cc8b7500b6033436e8b6f09022de202dc00d16ea040c19f8317035a2dec12982c7049a093c19f81ad031a16ec03f83bf0cca1e5c29a84d3071e016a081cb7302061d4c5bc410396f6040c0068b770b32264c3dc410396e601d45bc40c98cf6187a028cf931f060c2c110400d80a216b4064831b00a216b40648b7b02062dcc5bc83b516ea0cfc0c6800d0fb62dbc26984d50d0a2ff42dd8b270c6e14d41ca82ad11061264123829501521ec427184511226136a081c0c90ea62de2064c051020606342d68b79076a1ccc03a8b7509aa134c1de80c8820701442d68b7300ea2de2064cb75067e00c40a88297009e1a0a046c4230b8102267c38fad0c1e148421f851f02f501d65bd8b430769014603a8b7916f60224028808d0a75014606480510d1a2dba044c08916f601d453e8b79019201445ba8b77070e040c18c853a820712a40c6833f0b762dbc4e18487019a1c84081859f0b2e04dc4df821d0ce20ffc24541038b76241c2e6861b112218d410d408996f601d45458a8916f2032402889930bb61a345b7407588c22dd40068b7b01722de4064818d067e16ec1858f931e863c640288d9f03422dc471683b50e662d0c15887110a6e0e442f882d7119a0a7414a817d04ca02a402080550fd208340448103008216ec5bc83af0b1a193c32486c900ea1f8a081cfb504c23ad408184a9070e05942d2410396ee3c0c22b8883055a0c6c0fb811d1d92040c7c183310aaa1cf42b8851d02f6147c2078fad102e1da42f188d9100e225c157810f0bc234b20b2c56b07bd03265bc8b730ea62dec064871d16f103265bb8b43076a2a2c544840b111211cc481870d0ee1023637981de81071c6c389400996820022028cb7900a21d4c5b98b7b0ea22dd40df82ad0b76153c0418a890e3a023400b80550846059429288b501921a0c15e818682cb005c02084230b4a269c15e85db019102365bd8b790ea60ab40418a8916e616ec5ba81c3164e11f45e7817d045a22543dd87710cc5020e5bc875316e616ec2a78b7503862dec593847d031a0ab45e7831b11060ed431b82b111ea0a541ca839101521a0c22880c914760b6c3d8816480a32de47c98b7b1e0a2ddc78c875101723ad45ba81c51f6a367c0d08e2d070e11841858f43011a29f45448a8b1f06020c0e380511d921544198836d0c4a115426b8f2f0aaa1cf42b8851d02f6147c2078fad102e1da42f188d9100e225c157810f1a5a0c6429d436d96f62a2c5448a7d16f216ec5bb838709522dd45e781bf06ee14ec3d88a670e52176c0ad88950de611b44d3868306da11e433883910a8e18a415884b086ef16ec2a78b6f13860334483859f0b2e04dc00b867101920af20e3cb7b0ea22de40468a7d15162a245bb8b7311122d0c23984fb12061c343b8408396ee2dec5ba837708f61a0c312815b09ae14ec5b9808316dd01e653e895b0ee60472028c18d0b76153c1c38b7b09522dd45e781c7133a1c8c3f989c300f216ec2cf868b0b2e26ec09b80510ce21b441ff82b080f317344838155077e186c29c82df026e0fcc03c49078b9a0ada481cb7916ea176c5b780cd0c4e24e41958907082513ee38e8b78811b16ec5bb838709522dd40e18bcf16f60ed43998b4305622dcc1c8818d0be21a0c29b829502fa023402785cd09f6272a245c48b0a791d465bd8b7116ea071c4c981c50f7209822edc5db0f11135e3a88b7a894b147c0bd447d96f6091c2f8890f0935077e39481de8643205c7d6840f0aae1a5439e8f8704963e5c19042cd819a0b3219ccfb5081d05964e784da829b1c5423e407580aa05341ca8b7316f2230c26b8a170672010403a821d0baa12940b283ff0b491f3e20f84a507d51d2679885e28a771ec40e944b7948e249c3a4448796de033425b813906550eae24383aa891b1c344814487890e12345c2439d8b420e720c1c20f030605521b6c18d14ce1e5c1b6853a826f1f3c2dd8b6f00ba22441df87330c5618d409b853c88f72ddc254847b06ee0234341421b8f9e153c5b7805d11220efc0aa87330c5614f410d8137872a04da17cc97305f1242678c853091ef155c21e823d11ed15d628e857491fb155c21e86e48c971564281823d04aa088210cc8fd000608622e6c04108460f7a0cac10f0c960652249cf870b99122e29986350ba908667978f310bae124c24582188a631564791873d0a6223de2b887690a3a205c2bac17b1f5a15d2372c73d0ed208862b888170a3a3eb41108575881e147a125c24b0ae91b861258f9c8cf71b942ba45cd8dca3e722e4cf291e79156679385588a633c9c79e44ed89da) (q (ReplayFast.packedGroup 6 0x1444c987b904d101465bc8f9300a23c145bb8d170a4637ac067811d0d5e38b444b8211061637cc0e38dff1c123ed47c18eb506a21a3c17d83310cd625740be405181fe01444c987b904d1014604180ff1a2e148c6f580cf023a38b410886af112e2de4107899b1d921ddc22b847f1be6071c6ff8e091f6a36cc75a8461100e23ac02884611a2e148c6f580cf023a020c07f8e2d04221abc44b8b79041e266c7648eb5100e23ac7c984570616071c7da8f8306a23c0c46b8f4304ae23f46968f0d026e2152028cd9f05f619ac42a8ebd0e06103454584c31a5a03d44288f0f087a014207fcb7901062dd45a18b7107fe293c4c9847d1bd6345c29180cf023a1abc5b88df3038e37fc70480831b6636844c781050a5e09245bc83ff06f203fc2a682db1d921b6c14a845706163ed47c183511e0625947c98f4311ee38b478681470c8911f65bb86210aa6260c3dc8a33093e1c7c12382f300020cba1ffcd170a4637ac067811d0d5e14bc5b88df3038e37fc70480831b6636844c7810504922de41858fb51f063ad41a8868f16ee3c0c19884571f263d0c38e825701fe25741b6c85507fd0bd63f4892310c6150a129c7e70c4a118a0e3c36501062de47da8d170a4637ac067811d0d5e14bc6d9830b038e2de4041836d16e2094c4c987b904d1094e1b28d170a4637ac067811d0d5e36cc5bc808306da367c4c78df316e211fc46288f31c5a08443fc854d06163ed47c18eb51d7a1a6c3d6825306ca345c2918deb019e04743578db316f2020c1b68d9f131e37cc5b8847f118a23cc71682110ff2153475a8ebd0d361eb43bb820f10aa1c0c2068a8b03a61dc433142539e0a25747c9817c838f2dbc69582f501d619b41bc8ec91d6a11842a5855104a62ddc782835106622dc46cf847f01b610bc0db8e2d11e61bac42a895d10a23c3428285c9038d094e5a187770986227c129417d9e861c740be440d81062de45b8820f0eee115c716847f1b3e2d0c7da8deb1b66345c32c83f70e122c6444f878509861e746968ae915da06d421888511e1e10f4028c44500a10db65ba8341046e2d0c1a88b770eee0db454581d30ee2198a1b6c3f70b8e227c38b884681072dcc6f58d17023a37cc7008e0906ca020c3fc8e2c85f736cc206408386da020c13489930f71020e1b6847f1bd6345c08e8df30a46033c35787990a5e09242a68fb51f0636cc75a8ebd0d360a540418b771e0a2574185835113023d0c6cf8f1910aa263c2ac8f0d0e7a3c8c2e487690cf63e4c40b8fad0c02183c7c389310a0621444718e2c810737ac68b811d1be6148c06786af0f3214bc124854d1d6a3af434d829506da11fc5bc8fb51f0636cc22b808310aa1c0c1858e2d1e863e4c78c85e305f61da4781832106a23c8c6cf8f0f131e11b2116c5570d2a1cf411640838fd22bbc4ce8a630df6020c4c2417d8c1a05f223dc46110810db65b8847b16e62dd411b8b7116f20db41bc8b6f0682101c2e3436d96f22dc46d98d171b42263c6f5811d1be6148c06786af0f3214bc124854d1f6a0d44781833104ae3ad475e869b0eea38b47c18d2d0e3a0a747a1836c88f70d445bb436d90aa2144786836c88ef2dcc1a08237003600743978bc9109111b6471885088c7090c2f785b30f99076611b8b710b4221c41d1812103b20f921a8c6210b390a5623088ea84a70b5442540f59bd6345c4c7886f01e903fe6f58d2d16e237fc6d98d171b42263c1a88b6f023a37cc7048b73116203fc2fb87a304a503fe6f58da116e236cc68b898f052a04746f98e09116219cc07f435190de18ec14a41379bd6345c08e8df31bfe38246d98136841337ac68b811d1be6382429180cf0d5e23cc104835108cd1156479883f041107f6696884503fa350c6a087250f42190a228cf0f11ed10fe22b869509f110365b88d9f08fe1f7a077c97701dd102e3fb8477104d0ffe78688f687e729f410e4011839600421b6c5050b921da45bc84570aae1a541b6422d9f0e08b21b6c73d09f104de1b68136874f1c745bc437787120e9a149c29316e90db621987f906a31e8c47f40519f060142122c58d0e4a11bc4cc88e8841f1fa457786b1133a1bec5318b430eee074c1fb862d0cb2227c4bb86110bba1bbc4eb8157041e28320f8cf0d102e3c8c34a808883830a04122418796e207c44a840f5838203d40c342d79f120b5a044cf8306160222177c4cf0c42263c2198d9f0e4a11bc2c787fa85b71ddc3f785c305b3074c31642959a2e0a5443740c99f5a0322082c8f30ce60b6207fcdeb1a2e04746f98e0905b603fc08284eb05dd0b6e6f5811d1be638246d9898f0c8621e416d42ef881a162a16dc1b711fe22c216cc8f3041217dc321886e85af3e4c2bc8f971f5e14840bd892f0a3d0a765b983651c0237ac68b88e30dd60a562f584ef10f2041420642539bd636cc45888df036d07e67c486e080f706e418786210b1e01ec0fc416b96ea0c3c11b834102d61cfc43041f983720c3c0bb852d0e1607e2127c46f0f46250a126c3bf0a35092e5778a7d133a2b5c177422d8dc20886125857483fb04dc0fe89ad0c76036a10ecad70fd22b1a10dc40d09dd083e45e81e2838f3e0c7828f93038d07f63518136804318845b8858f02ee20940dc830f0aa614b40fe802106a21ffc2f7851108c61c2c36941f196e21634310862f0aa6) (ReplayFast.packedGroup 6 0x6c42818d9f050a3c0a05bcf831e8603d422b8f190042118468b85231bd6033c08e86af0a5e3ad42a58e2d112e1a3c38e8ec9100e23ac2aa873d16de258c0e084cf061616341d78d2d16e637fc09b80b7168619640be85e307ee18943b487850fda19ec49c824507da119c33986eb10a23c3c084410d80be217a084cf23038d03d607a857b00a103d65bc8d170a4637ac067811d0d5e38b444b8f0500423ad46f98b7516ee061c23f8db312a2367c4c7884512ba0e1c2c686210dbe14bc2a5868f06623d0c6968b6f1f063c642ac873d0616091438e843110aa214478685030a0a24c42e48f870ed21b8433d808880432dd407a802081ff14d45fe853281eb05345338b7880432dec0108b78817f3af42f18ed10ed2210443e822c80c720141494021804236cc68b80631b42263c5b8830f02ee34b47da830b1f0637ac08e8df30a46033c3578f430e3a264c7168ec902e21ee407486310422225c0fe85a113361b6c14a80bf08ae3e4c07a823708163c0c4b288f71e1a191414e865905b218942a4827313e2026c1b140f58042264c7da80631e861c745b887b90b4202fc7c984571a2e148c6f580cf023a38b410886af112e266c7648df31b6636844c781fd0db60a54187830b1f062dcc0a38b431d7e191438183f711ee091c786840b1e0502fe5b8835116ed018e0318b7a816f2dcc6968b6f1bfe08247648807026e02da031c02113261ee4134402180421c542408b78804301445e88b6f017e2dc44c986c3052601445e884cf017e2dc42c78b7b00422ddc296830f02ee2dcc0e086590c4a199c385824704d60fda010cb710b1e2f440108062817f2dbc0288bd1017e03d44c986c3052503d607f8b6f017e0d040288b7b046e2f444c987e913060bd407a81c111860ba43e0813a81ff2dbc05f8341046e01445e88b7701eb293c5b78b7905e2188435284cf0b6215fc2b4899315ba260c2b087ed12720ba4095802912c222143b140bf96de01445bd84cf16e615fc2b48993017e24e407a81c10cb218943f680ff02ee0c3c1e38545007a0f041f685ef0e1503fe5bd80f516e6070432c8b1f1632264c3f487c111860bd41488b7881eb2ddc1a88b7b017e3b245b78d2d16e638b409b8dff04123c144b28b771a2e148c6f580cf023a1abc29782490a9a1b6c14a847f1b66367c07a86451e1a2de417a8d9f16f602fc7648add0fd2264c7c98b731c5a37fc352847f149e3d0c267830b1f0637ac6d98d1714661ee431887c114ba299407f892d0e76114c2788d4303de155c21e85050e7a1da434a8571028103fe4b0869e80532dbc0298029082903a607480e70e3e111a031cb71061e05dc3108511070a166c0cf80950c8e0b8413880630e6102de0be871880a301440868b75099e06f408481a3075e0e1c1a8858d0d3e13240bc8b7b01fe08dc05b8b7881ff2de45b987150fd21ec4533842d0f121bdc07f83730e1e2944559835505ee06ea05bc7150b1a0e1c3108a670f121b9c55983d70e9e02dc04a810483470424527842d16f10426028810d16ea06f423f84cf0c4237ac68b811d1be6148c06786af0a5e36cc5b78d2d05de231422a824902123ad41a88627048a1a3c6cf81b7085e3af45bc8f190d361eb438e88550e061564107836503be068a107c051021a2dd45b781091e32345c2918deb019e0474357852f1b6634b41778df3037a11fc462845504923ad434783511b3e18842678627048a06dc75e869b0f5a2de438e88550e0615645b98dff034638b407a41df9c5a1baa0d1cb791e320c2c7c18f430e3a1cf44288f0f1e4617243b4867b038d0426028810d16ea2dbc0de84cf021208dc1a08add0d4a260c49f89610d3d0426028810d16ea06f45bd8b7316de04340288b75021206e45bc8b430d4a293c2678621132615b42c181df0f7224e451987ed0ac2127c38f82f30d3e0fb40bc815f03460be430c41bd899e16c43108b7100f6154c41281bd0482120a084c10900a1071e7c98f830ed2205c0448695129a24c209bcdeb1a2e04746f98dff1c1204dc5b9412b825614040aa419f96e205dc40c410d96f62ddc524810d085a2de2086cd2d16de345c2918deb019e0474357810d033e38b444b821116ee2dd47a18051099e0c2c23f8f031f0637cc6d983af0b1a070431f86591b3e189458c8b1f131e189c42282450a9a10dc1988ebf0d3623e40e386451e1a2de42ad8457087a1da433d8f93102e022434a8f191e45071e3f4899d15de0cb43188ad1073626f449a8612833f2ddc028819f03832aec43f866303a5067e0cf8b7704ae2de20cfcb73021a2dd411b805116de0d040cf8b7716ea133c1d7858d0fd2230c20389930c7e24fc3e082f502772de409d887b0fc207020cfcb7716ea3d0c68b85231bd6033c08e86af0a5e37cc3cc82491c0238245b9836500a2133c1858f031f063ad41d7858d0d1e18fc19882fb116225745bc8f1908ae1c742aa85e310aa1cf43b48f0d0cf63c8c34a8f870dc202220a0c817011104ae5b78141025504de335813705f505f675e8ec91da211ea086c10d16de2ddc5bc8a49085904360288b710b1e133c5ba81b9061e18fc18183b9076e17ba028c05116f5041613a8469064e2582075c3130cb9020e764880680a32de404181c700a22dbc07f86f7128e2d0c0758a670e2a0434450870e81ff227c0cf405181fe))))) (q (q (q (ReplayFast.packedGroup 6 0xc8a0a0c2bd1175044e4c987b904d103660a08b7480c301845bd40bf932a0552030cb750042018405f8b7916ee025400e8621085a1cac24a8065033e2dcc11b833f031a080205fcb7900422ddc0308b7501b23ad41c380d71f6a0efc38a8f431e0a11847648d170a4637ac06783511b3e060471682110aa20cc435788971be619b431085bb06163e0c3d88789134e268c089801f0f0e05d4313850f0b5a165c2cf862d16e6380411b833f009638241d287f91e3218d410c80be82273c142308ec90a4637ac0678d9f030208442a883310d5e225c46485d71a56036c089419f968612ea089cf19017d03661bc8b78817f259405f40d78b1a23a2030cf0508c23b2468b85231bd6033c5bb83511b3e060471682110aa20cc4357889700422dbc78c8b791a5a16ec1858f831e86067c7da80611272269c4c989a513463ad440388d901ae38b45bb83511b3e3c645bc86211e0a0c2c7c1880b0c4e16b43168f930255035e2eb88c90bc61c943b480db107608b2030c02116ee2dbc5ba806116f62de40c4838700ba18842dd871701ae036439f82bd0b6600041c884111252105c158831f04ca160451b809508ee1cac16c849503c2044c2584061833e3ed45bd8b79068e38b41a88d9f1e320e1c02e86211e0a0c2c7c18413030e01841c7880b0a8e05d4313850f0b5a168c7c981a302562d0c24f878507e9068e4c986390345067e7a18f0508c23b2468b85231bd6033c5bb83511b3e060471682110aa20cc4357889700422dbc78c8b79070e34b4310830b1f06133c0cf83af0b1a258c4948eb50d26175c40380db0aaa236442a873d0bc63c343b48f230cf61a547c386e10111068e1a3805d0b76060c1348b70833f2dbc5ba83470312017431084cf132624e40cf82ff00c215a43fd419f81ae1cfc2418410830f2dbc02e841300c224120becb1f096505363c2875a81b737ac6cf81811be62dc406d82270ff219cc6f588450ff213ac30441478e2a043209bca67029900166f58d2d021e37cc7048b6f1a2e04dc3fc866b000a202423784ee82830c3c2be4137821e37cc68b8e090ff219ac46a821a8257345c2918deb019e194407a88970492266c7648b7306ca3804696810f1be638243fc86db052a3ad475e88550e0615645b78f0d1e46172411e85710a3a05ec28f840f1f5a205c12c8255049e140c113846c821b293c1c5899302e2149a082c6250cb102de39a8a37068a2dda010c02116f501465198267134e10e2010c0210e3a2de2010c0b70042095c5bc402196ea2de45bb810d1c5a00842308f051d923ad468b85231bd6033c08e86af112e201c46c80b70e2a01445338b770dce1e2407a854b0aa20cc47a18df31b663e0c23f87b113460c2c1a88d9f131e211442a8f0d0256269c3108387099e163432786491566204455d894f05321fec31682b9012a2dcc11b810482573ed47c98908821b0d445b840b7816e2de2084c3511b3d02de0108eb51a2e148c6f580f5019e0474357854b1c5a225c34780b716ea0c2c7da84611be636cc7c18f430e3a3b2440388eb021a115c52481090b5a3e4c09d877710fe2dcc70089a706ca38243fc88550db223dc0958d2d16de345c219898f0e4a11bc6cf83bf073a16841a8881f0c4a0dda095cf0d02823c0c6e2895708fe18840ec4109821a115c01084611d6a345c2918deb01ea033c08e86af0a9638b444b868f016e1c74764880711d63d0c1858fb51a5a37cc6d98f831f26051c0958f93021a115c01084611d6a345c2918deb01ea033c08e86af0a9638b444b868f016e1c74764880711d63d0c5ba830b1f6a34b45b78df31b663e0c23f817d1b3e05dc1a8803d1e06094c46c88f71e1a2154422813708660d94392846f0ff20efc7048e010cb2189408484e882fb1fa423f84571f6a37ac68b88dd108a215436c88f71e1e21444718437168619646a18d4107ee2c643d287a70f0a0fd45608aed0bbd051e5b88da106a2237478181fd11b20db20a0cdeb108a215436c88e310a2114209dca8b03a61c7c42341098212143a095cf93021a115c01084611d6a345c2918deb01ea033c08e86af0a9638b444b868f016e1c74764880711d63d0c1858fb51a5a37cc6d98f830b42168c5b88d9f07ea11fc3f488dd108a0f9c42a8ae915da1b6409588511e1e10f43b483211e323c8a095c8dd1bd6345c47184370daa350c6a08b1f073104367828021016e1c746f58d17023a37cc5bb835116e211fc7168d2d1b66367c46e884510aa3c342308523019e1abc44b8eb51d92201c46c80f50a961a3c4758f4306163ed47c18f93121104261c1812081eb033c29740c98b1a0ebc1c1841d07d102de5bc805116ea03d468b85231bd6033c08e86af0a5e008475a854b1c5a225c3478f4317a216341d78b6f08c23e0c6f984571e320c2c26781c10e3a3b244b1880711d6155439e80b706ca03245b78341046e1c745a186590e120fdc3128b190f0a230445f83a30fda1bc431889390fd20fb438b87dd021a0182064ce011c121fe475e88550e06178c3b4867b019218847818f9303e103262918deb019e047435788971d6a3b2440383651be6380470487f91d7a215438185e30ed208dc7c184610a5e152c34788eb0aaa1cf45b78963099e0c2c2c683af1a5a36cc1d187ed08fe091421988e310a23c3c79186951f0e1b8406485090a0e) (q (ReplayFast.packedGroup 6 0x6a42308f051d6a3b247168d170a46065432b8deb0d5e225c40388d916ee08341b28df31c121fe442a8f0d022608442a8833101d63d0c3b4825b16ea08dc310838716f23e4c2c684cf116e253c78c82851b3e13bc3758851024a140c44682d70a0e1c9c12685d683533ed40db812510a21bac0ef84671b3e06a42af82a704c9071e3f48b7b14fa071c4c982f50f8218c452e829105ca2c5c24e41858e5e24020b0c63114ba24e45928a7d0c6e2dd41a089250f862b5c3f4838709660c5441783f5095a12f402483af0b2a258c1f084ab14661c5c0b0806d0af606141f6420f8e2a1e243d889a316f61eec18c8586841b2de45bd8b7716ea2dcc5a1821900f6010c44481030e1a135c3ad8a89035618c4083820f16e62dec0218b1b16422de408185ad16ee2d0c4448473070e24943ee8699041a0412107c35116e1041626e83d902f21d3203dcb7916f62d0c10481c914fa19841238785153218c45338b6f07ea258c03d8b7b16f22d0c0e4878514fa198454c83f50b62133c2c683af0c622a7c58e8b170412041412383870fd2083c3ee81bb02ee0c3c2e886bd11dd01ee03d8b7084331c745bc420f96f62d0c0e4889f114207940748ae30d4a0e4c527862d127213644b483950e0226d20f2c81503c905065458a8906321dc418c8140841b25445bb420996f62d0c44481c883172dec53e82ad1106062c1048846832b065408e420992d6231a100cb7b0f5e1964593804283fb178c7868865036d07c67c9830b121107be2c784cf0c7d078653e886a83bf345c5b78d2b0cda13ba0e4cb7b0392127a0eccb7b14fa127a0dbc30b036d009e18980268393315424d41c794b6252a0dec25b087610fa0dbc76904b6223411041a3876a293c5bd86e310ae068c2fc41ab96f6074c03a41a392ce27dc4e8419f853e234a0c3cf93061615c4044418396f62c9424c80e9076a224c44a87bb07261b2c4fd863082c32dd438b87150ba504ae5bb81c902550506201814a8257214c26541258a0a2082089c4450b9103ae78c855881b7239430140b7833e2de2010c0210e3a2de2030c5a10d69010e010871d16f100be26f8b72804f1f44488875c80432dec5ba8021005e009c021825716f1010e0bb81ad0b420c3c02185bb16de01741a38b79016e062403040b78036007c0c1408f8e722dca017cb7516f238b401784cf1f6a009c010825716de06242d68f191a5a115c5248f431a2e148c6f580cf1b3e06043578b7108c20c2c7648f830422225c2a880b712ae11bc08980db044e3ad475e86db10aa1eb438185e3011e1da41338939045a1c7c4d18f230c5a11b478740b7805e2ff42d68021004e095c5b78347031229242dd80610036007c0ba80eb0972099c49c871f134e268c3168b73046e0a9402589010796245c31587c7016e06aa075cf831e86009c22b802104ae2dbc78c84611d92345c2918deb019e367c0c082110aa21abc44b8b71005e16b4267818900c2006c00f80eb15ba068a075ceb5100e23ac2aa873d02c23ed4269873f1a5a0c2c20985e5072a02a47c985710a3a05ec28f840f1f5a205c3b485e30db2215400280db1c021e8c5a1833a816f0c24075402f9c5a00840c4802704ae2dbc78c8d2d08ae29247a18d170a4637ac0678d9f03021abc5b8846106163b247c18211112e154405b801712ae11bc01780db044e3ad475e86db10aa1eb438185550bc61cf43b4867b011e099c49c871f0e36268c0e9862d11c621447878f23038d02de0108189004e095c78c830b1f06018400d880b0c4e18943108f031f262244399849d038204ec7da871b0eee1954095408f84ae2dbc2dd805d084606c439f8b71002e00bc00a84571e86345c2f285f5075e0af4136808e80c3095c5b783470b76018438f86dd0e36061c49c89a71346232416c8476811f2dbc78c85e30ed211bc00184611d92148c0678d9f030208442a886af112e3ad440388eb1f6a017469684130bca04941ca80a91bfe0cec27788d50dd621447878f231f260c82030c25716de0d1c52486f104ce269c0c384110df900be5b78347080e230c089831f030d00b62a08597043d009e5bd8b750042018401385bb00aa108c0d881c3179e1a0c2f7802d16f21c545bb808f02b60e1c00b80150c42299c3c48379085a1ec4373802f009e02da017c9a713461cac01785f505b202ec2cb859f16e609bc0c687d10c6a0a5a016ce2d1e0a01841fc8ec91a2e148c6f580cf16ee0d446cf81810422154419886af112e009c01081c51f6a2dc47a1830b1f062dbc696846f01b63c64089896510aa3c347c98530804f2dd4010818900c2345c2918deb019e2ddc1a88d9f03021abc1c383f91e0a0c2c7648f831c5a084444b85510662009c33681b70e2a16ec02a842303620d1c39f8b7902820de421687b10f12056c25589a7134600b416c8919041906de69580db16f23b244b287151e860e1c1bc842d0f12215425589a71e1a253c7da8f191f2614c2013cf0500c20fe47648d170a4637ac0678b7706a2367c0c08e2d0422154419886af112e00840c485bb00aa108c0d88b7106163e0c5b78d2d08de036c4b28b6f16f20d1c7a180550b761cfc0a0815b0226215478681b7127226944d182d916e606340538027041906de78c8017002a17d41d78fb51f2614c20d8c391075a105a089c42300aa264c0898939075e) (ReplayFast.packedGroup 6 0x20dc26e817910e9012657684a0806f1ed4427402d949e228a015c5af088200b2014cdc51b8e08a41fe402796f62c5c59c849c8043261c5bd401187020eaa002c46116f2004412b8d2d1e862dec22b8e2d1a2e148c38e8ec900523ed40158deb0042033c07a888714fa1d5c3288e0116822ce444b82491336078475a880711d60014230802b00222de45bd8021110e345c2918deb019e194407a8e2d112e092438e899b1d9200a45ba825716de2c8c3f38b7314fa18dc0f08eb5100e23ac1b28e011f6a3d0c22b803700922de4008825716de2dec0158021110e2dd45b98029004d012608e8f031be6236470485570ff22154786843d0ed2096c21f8f191e4500165b88d9f0d2e11fc3f48005131a3c6442a8ebd036a155438182270bc6238c3b481bc806f2dd45b983410b7601740c680d9069e06b40888563071e104a015c02916f22dec008825716de2dd43718b2700860ab45b98341006e2dec15685890eae00ac44a86310cc6052c4fd83dc806f1ff401b86f10c6221fc3318717118e299452e813b1366068c1fa8001076a08dc31b85a3167227cc036882316e60d4445388a90f922dc4132817d0fd20c540e884dd08ba012405086ed076205ba01bcb7b055a2c9c4d189a50ee2231c3dd81f30e8227fc24d402996f22dec38e801104ae2dbc5248b75075e07042d8896304022dcc1a08237006e2dec0e0820116e616c41d78b790e3a095c5b78b27138218dc37889390e2e00a403688c9099e1c4201bc0211646162431b87c900ee0614132805107da000c01b80530e2e1c6c18f8939036221844618abf15661dc40b5832702ba048c3c98149096a1e3c05380a104c6012415f404396f62c9c444807e80572dec53e831a80230c2c5bc8b7b1e863c145bb8e2d1f26345c291871d1d9211840088f83008600ac03d8fb5014a2dc46cf89250302195c29780851d6a08fc2a8833108fe1fa40928b7108fe3b242308d170a46367c0c086570a5e3ad411f855106620e1c1858b791f26299c69680eb14ba29945b887e9124a2dec5a1888900ea135c084847316422c6c34c8315020903ae1578897100e236407581f10e7a3c342b888550a3a234c0bd82270a3e093c3cd840e824b18c44d289a302120abc44b880711b203ac0f8873d1e1a15c442a851d11a605ec28f840f1f5a3c6440b87690bc6093c1138d2d0e2a0c6438785e70f6a10241b841098e1a06aa052c01106a22dda044c9f31e321d2203dc02b16f600440218f8316f21c742308ec916ee0e1c1858f431e0a38b47c98d170a460ebc2c684cf12c63c6403d8b711b3e1dfc492847f0fd2195c29780851d6a08fc2a88331014a0abc44b880711b203ac39e8571021234b409289a513462aec55987bb0d4204bc4bd83710dbe178c3498769044e205c4698088824b2de45bb80110086163403d8b750e3a00ac5b887e9014a258c2d884cf075e24e40924089832e0222092c3870c42189c0c1801507d904265b889250e2a299c3d883190f121b9c3878ab30532082a052cb7916f601d426b870d156207fc0d581790cd102165b887e916f61a444c982f50f721f0431883b516720a4203dc01106a22dda015cb7b0022010c7c18b790e3a11847648b771e863c147168d170a462dbc695866d010a1c5453387b1085a0c640ca8eb506e61e243738a510356074c38782af09820ed444988970aa22d0459c897b100e0cc446c802b1f260c2c7c18ec908c238b468b85231a562dbc3368195098215441988eb5055e225c40388d901d61cf42b889a70b1a133c1eb8f190e4e178c3b4881701121a5479188311e1a21544698109053d00ae7da81f11e1a21541a88b711b3e0e5c0cf401196f22dec38e8ec9041a3d0c7828b771c5a2dd47c98d170a4601ec53e8e01035200447da802b16f629f45bc83b512b6225444987710c6227cc7988f1914ba2ce45a0820f1a5a091c0088fb503522dd45bb871d00f61184764820d1e863c147168f931a2e148c0f0816107ea36845668ad3030206d441882af0982110c11387990aa2234c198896510aa15540fe402b9bd60d9406780f5123a225c124899b0662009c5b88d9f030237cc70487f912ca03ac43588551e1a044c0db812510a21bac78c8f230d2a3cbc798824f144228742778d2d14ce10b4528821d0fd218640048ae9134213c43df89230cee0dc2013c2370c420e1c2d0803d111605dc153855303c20af42d9885912f100461068b7503520d045bb8b790e3a01ec1c383af0b1a133c2d880a516e2071c0088b75041a2de45bd871d035202945b88a7d16ee01ec4ad820f076a091c44a889316822ce43b88160802318840088027095610b40c1803700a6108c01581b10e7e0cd2013c2370c4211c42d883af06820e1c408894f083e10840c284771792232401387d4830711dc1df851b119102960d48b790e3a258c2c683af16ea2ddc03d8387041a06e410c8b7916f61c741d781ef0c9211c42d884cf0b1a0d0453e8b2512b6083c0c18637048e2164388892b1116029403682390e961cfc15a81de8433188411b829313060a120efc391102506a65ba8b7716f21c7403d8e0108c23b241c3820d1e863c147168f931a2e148c5b78d2b0cda021438a8a67041e065475a87890dce37ac32b86af042237cc4d38621046e0d9444b85511c12201c19887f911b221540758f0d0226))) (q (ReplayFast.packedGroup 6 0x522060c10f1b6611fc0db40bb86222dc40a9882c817303343ec40b5819e1abc48e89330fe10126446857901b201240bd40a7800e17ec1bf85ee811b0ef408040898272128c08040818c920ca203fc241105501e6276852f08b637ac067407583362182021c0c101c2010a039c00716e901b6486812e80b7201c1858f930c1611840494021921a2364010405194ce014202cc5971215014638a87128093147c18580ea808702ec5c24007800e2de2017c90d12ba008639e85e30ed200267c9830b0239001e5bd800716ee0ab40048a890276231c44a83d50c9a27fc3b7400d827629241ba40099c5a2dec0038b77008600340178b7316de0d04066800908c20c2c0108317055a2c9c7818f9301720ed4441823706360fd4163867f1d92266c024818b16ed01267c180371d6a230c52289ab0f8900de6d98d2d0f02016c44b84571e86201c46c89150e7a04743b480890c6100be003825716ed00260108b7b000e2ddc0218b73164e270412b8b6f1386033432f8009048e1812010cb7b017200346d98d9f03422dc423f87f1000e2ddc021805b032a380442d88d11c5a234c2a6806d0fd20ab422b8b271e063e4c7a1830b08c200845bd800716ee010c5b98b27138200bc003825716ed00be5b789c3019a00240e08636804301e47c18021151200bc75a89930322230c522889b15ba255431181bd14ba2994574810a805f3d0c0d24021910607dc1348eb51d922574305891510ce1cf421e80a68013133c2d8871103521b4418f84cd118601da003cb7b000e2dcc0818a89151600240168598801300345bd800716e622243198103001234b40218f0504123e0c22d8dff061611847c98e2d017236cc5b88d9f08fe06843f8865b0bfa225c0108b710fd22dec5458a890b1a2ac40ff8179091900860c287f90a9a008475a8add02cd00867a186890222182c38e8ec880132dcc444853b128e1714459802e800f2dec0038599132600244a9835080132dec2548317008a166400485a1070e0ebc2d8829b03de133c0dc808d0c9e02040d48b250e661982004c1371385001e185838708c212a45bd8e2d01723d0c0068b710fd2016403c8007001a2dec05c8e2d08c20c2c02c8b710fd201e47c18db31b3e068423f87f11f263d0c4448893112a016c3b888970012224c44a87710249002669681d10a9a1c7476486db00122a2405a40099d921fa403c8f831f263d0c13483b51d6a182c4bf81050e7a04743b480890c61001e01080731d9215440038b71028200243d8802116e21fa424c8b21085a249438a875f148600dc38240079a5a01d45448a8b00fe01243198b430c4a2c84492870d118e1d6c0d58a331462051402886990eaa1f74003860680ff38b40068b7108fe36cc6cf81a10fe2196c69688dd00fe225c2308b7b017215443f480791f063e4c7a181d10db602d2088c8d9034501ce3f48aef133a0b4408a807311e2168c4e183fb0b9a06a410a82b6816b3c64049860b005a3ad2049c97f020a0444091407596e211fc6d98d9f03421fc432d88dd00fe225c3f480791f063e4c134807505423ad40e88f05100e182c4b281a280e72bbc4ce82790a762b0202ccb71070e2dec1d785b10b1a22dc267808d02e6057c238834100e60d0423880cd075e0e1c2c6808d099e0a6c2d8800d0fd212a45bd82471112224c44a8c3f10c21dc4193830d0262270c32081a9077e185431b82df0cba2ac40bc805880e701cc0f889c3027a1902039c0cd075e0e1c2c6808d099e0a6c3f484a9076a0a844bd873300e6109c288851904fa024c248854108f202d424485e90baa0e841b48925039d057e0b983af070e163404684cf053612a45bd8b6f02be2dec5b787b1112607aa0afc1f1076a0a844bd84270a32024c248854108f202d42448065066608dc3b6413d91ce06a2098c4cf0b621fa453381f10f12176c31b87790ef61df40d482b302be063c42f861912e604f409841f195122a2c55d85da82e70ebc1c3858d011a133c2d88b7116f6256c53e8ad7164a224c44a86370ee206a40af89c30f62299c31e81730bb1060e3a182e682e7011c0c186ba81030e1c45c826502e6081c1118081133e197202cc9b907d5003e02c800e83d72dbc5338715085a1c3c3aa831c83bf17343ca419794c6172a0c8cadd0322065a0e8ce0116e606143514197832e2dda0e3c1350082108c44e41bd96e21ef43e9412b92c60fb2085c10b123e04aa0dbc8dd02c106d636e848116dd068e0828867034506a6388892a834b0c2c7c9895d122a1cf408e87691e32178a0d1c1130245067e5318989148a28ea016c8c70059065e52281a4832b1adc46e4191890a2dc20c2c7811b662dc46cf847f11ba216a0b3cb710d4a24940b34171918e05c42234183936226a451d418196ea0c3c0dc830282fb29240f5416f8ff226bc0b0400b83da002a0b5c8cb0829058647d86a30a2e19aa088c5e30226115c088415d9c022dcc1b284ec825f178c091412594ce18c2091c73d014f1da408e4085810a1fac053411d902e19ec06c80eb09490446782886682131c5416a8846820b3c6405340f58f021ba41b540eb9f5a0ce206ccfb50a3903264758558814f13142ac40a586621562050c8eb0aa90216262855680ff21dc21a407b85b22dea03bc0c90d4d0026539800880db2b6c25b405196e21fa40c88699109a) (q (ReplayFast.packedGroup 6 0x1d8433c835710d220e40e381f483072dcc18880971039057e1068b71022e1fa456b818f158e00145ba818303762bb424c818b02be0c541b98b7883070c440c781790932019c0db4117841a2dc40c78ad7000a2dd41888067041e00141068b71031e2b5c1fa81170ee21edc0c1420f893206dc0bc81838e8e060a0f9c31f14ce1b42073c0e703e5083610681d316ea00145bb80070bf608dc5b9810306ce2542106cb770b320012105cb77012e040c32c839f0c4a25f2104c7f9116238ac013886e840f2b1444788f111310506269838d0a7a05042de8ac483732dc40dc882c8403084c5bb41df83be0012014c007005107fe068801309c9076e0ed8004824b251c092414195ae0502031c00700c5036600380d883fb190400241f38206106205cc31101710536081814c83e30fcc5bd4137826e2dd20f7c4a90009042e002810b16f501fe003807e83d7001c3a241e9800e2dd20aec007138d01e603c815c83cf2dd40038deb019e07b41928db283c308444cd41db815a14f20ebcd9f0181001e0038004826304c45bd4105820a2dea0a6c14d16f5040e0818b7a83a707845bd40b7816e2dea047c08f16f507060e08b7a83a3092c5bd41cf8d022dea0dec95316f506de3f28b7a836b1ee45bd41b38eee2dea0d7c78516f506ae2fc8b7a834f0dbc5bd41a585e62dea0d1ca8916f5066e5428b7a83332c645bd4197963e2dea0c9c89f16f506464508b7a831f29f45bd418b963a2dea0c2ca8b16f505ee433814f829e2de20b9c005000e090c41e41678c421a1a0abc59116e1053e78c845710c9052e35588ec828b1aac0a7412382462322097c31f146d048e00a801907d9047e5b780cd04fa24e419540998712143404c4119800a0c4406d410793461dc445a89d3045503ae2d480db800a20143f4882c80e701cc00240d584a20aea058c9a7072a26dc3e340ad800e271c1df40a7832e2de204fc66f0332134204dcb711b3e030438a8d2c811b1d645bd4089848e0e7a040c08b1039018e188850b0a1a0df42f788cf0291009e002802716f100de0038153093a1894362402982a6264424e4027805229240318b7b005217fc2f5828108fe2dc401381770102001c1878dc71b8a21b443980890fce132c1af809b071211a401b811912da259c0ab84e701b61b5c083808d093a2ce446181db15b20a4201bc12f004e11fc5b885a1008a3ad45bd8029010202242ff85eb0502018c185835f07123e4c78181771f06202c1698ec908c2038401b8b7b000e194c5b986330cb21e140064037844a09941f281af07be269c32c849d0a5638b401b408d8a8a371c2d68a8b0a2a20042d188030b7a20cc41c854f05d902265bd802908fe2dc40bb80071b8e3714436887316322c7c0468b7b0052371c6e2886d10e60222046c0450b420a4451d89a7134a268c1f282250ca62dcc3bb807a81132c7c58c82911185018e23f8b71004e001c2fd81530b5a2542013cb7b0102001c2ff85eb005211fc5b8830f1b8e371443688731016255c53e815300c6269c0f087af0eae2dcc0228b790502009c5a08287011212a40b280c704f611d40f483e081132dec591847f16e20d7c1c4896f09ce10742d0834c80c702045bd8a7d07ea2b4c0148dc71b8a21b4439875700c628fc1728b7880c700a404087af16e62dec3ab873312a611fc5b88a7d07ea169c0a98b23000e0c3c6e38dc509c603545b780630e5e2294560868d044a0d742de81b303ae02b415e823b08ca2a7408f408188fe2dc40dc830f105901a67c18493030d019e0b38b7a80532de45bb800509522ddc5bd8005012e001c23f8b71061e17fc405895701022ddc0348b7b000a11fc5b8880b02ce02340148595008a0ea400280450b2a025c003830f00ce0ebc1f04081904e05dc3d58621048e09c45b980eb058a0d9c24f84e106c22a2c54486f500e2052c053866e80532ddc5bd808d1b8e3714436887314fa009c0a28a7d08fe2dc400280810372059c04b8007061e37144ab83cd0052264c091857b0ae6027c04481e7101e1e2c13d8733016209fc163414596e603ac32c849f163a228444f8291072618c204fc0cd0369022604484490c6102365bb806916f6059c0028097000e11fc5b8830f14fa009c23f8b7103c2011453e8dc71b8a21b4439895702ca089404689a707ea2b4c1488630811b019c1f081e9101e09ec0a2406788be027c3638067011905964ba8381083a0592034cb7b00d22ddc002800708fe2dc40b385fa805311fc5b88dc71b8a08bc01483330c9e069a091c30716de048c2404167848e08dc0a281c880d32ddc0028097000e11fc5b8830f0bfe202c4ab882702ee1eac310824704e22dcc5bd80eb058a127c1b384e115162a2434386f5029601a4053c159014d057e58b8b7a82a72dec123823707ee05160818b728283168c35a413d8b76153a09cc193026d04c60758130826f0c44166413185e6126a097c21708fe2dc2092ca670d5a1bdc3c641238dba0bf206dc2ab01b62dca088cdeb1b66367c0d08b7108fe1fc40f686af112e38b2085cb75000e0c4404b81030216040c088824703b1044653e8b75000e0c4404b81030d56189424e410b82ea1884019827100fa091c11b82c109c2127c08286f516f1041631085ad03a624f44af410396862de2075cb4316f1038675a84610196154206cc5ef0d9a) (ReplayFast.packedGroup 6 0x40c04d83f7012a026c0098b7501462dcc37d81a501de2de2051c005062206e204dc1c1002502560028b730112064c0c88393075e004c5228b75020616c432a88c3063e048c04881c1118e1d0c01b8967027e26d2044cb730206264c0da849e80e30014007801316ea03340e28347115e0ecc0388013033e2de2038c05d0b6e1f2c461831f02d501be5b981030936164c0cb82ea801f00140078b7480cb0014188824103960bf201dcb7301d201ea01ac1a50391004e002803b008a00d400981d116e1004e00f8963000a00d401d801307b62ddc2548b75000e025c066831116e6040c1e78067039201bc1054035800a2dd4003803b00260f6c1e183d3006a2ddc2548097003e03341888b730c4205445bc829b0cde019406b801e80cb09f41e78145012a124424480650bde02dc051871d000a03343e387310b6a16ac39b403b800a2ddc2548b75012e007c0668311074204041e78381075e00ea037c0e90336069201dc00516ee12a404b801f0c42163403783ea806b00d400f4013802600ea035ce2d16ea001c6f58b73018a1fe404d8d2d01f21be201dc00516ee12a403b801e802700145ba8b77095203345b98133002618841c3866f00d6025403282dd016e1cc2009c00516ea2ddc25480b9007603340998089066e0d2c05e800516ee12a45ba809716e6040c1bd801300e211e43128660817b17bc0354089800a2ddc2548b75012e0c445b98103058e22bc123837b0936189423c809500ca02dc398406b800a2ddc2548007062218841c3806b0cdd01c60028b7716ea001c1888b73020601c40ec818f0111004e002801f07662ddc1bd80130952025c14d88110b0a16343378491017a207a09ec0050c9204ee30e817e815309bc05481ce81af007400c838301ad00d600281cd006902565bb8095139100360068b7a821304245bd412582762dea08aca7d16f502165bb8f0312ba02fa02dc05b16ed010e042804282173b2407240f98f220492073cdeb0b9e08240b08e151c2e255c2ff82c481cb3ad446d40d191561e040d08d2b0302367a064c31f14ce1afa05fc0bf16f103160eb8b70818716340b140c1803e2de478c845700d9015636d8054817f115c1e4404f96f23c6402740af92fe0212052c01f0d6e1e02050c02f0c15027e13282b91035024e6d9801f1b3e065469687811bd605847164083814a1fac48a407381f603e42d2405f8b7606c40c4868480b73c0c0bd40558c16024a027c0a10192115c4cb40439e0a3c64052402f96e63804383401f80e600145bb801f02162dcc1a1823716e9007e021801f048e127c0818b73046e2dd200fcb75005e01cc00280e716ee0e1c254801f0ce20164021866f0c42025c18881eb00d6052c061826512ea1aa4100848f0b3e02dc5b987d1066603940738b77000a12a435485a3041a2dc41c3866f015e1fa42158405083603142b3402f80e600140738b77070e12a400f80430cde188404b8b6f16ea0c44066811900d6051413286a9015e168c21584050f8d007e4d38b79003e138c6128788803f010c5bb80e7070e0014254801f0ad6173200fc20d1b3e06845b880731bd6033c696810f0d5e007c0028b77012e1884073815109520e1c5bc8f430086269c1d88bf1075a3c6475a80cb1f063c142eb8b750622017c1de80d90232013c56185a307be38b444b868f005e03045b7805d000a03c41ac4043800a2de45bb8151012e06140d18b7500be051c02189a7057a176c068804f12721792021c01f0b5a01cc5bb862101ce189c00284a9070e19bc5ba8311010601ac0ef8265028e16ec021810303462de404b86710d92052c247809f016e16fc5b786f5119202c44dd819c808700145ba8311003e16b41068b7100e62ddc31080e70c4e38b40d181851e322de425483870cde3ad40658d9f034237ac06780971f062dcc700865106ca08dc0ae8897006609dc0ef868f0b4613f42cb859f00b60a8c0ae838709520cfc09e818d017e055429b867100aa231c02189a70f12049a02dc8ab0fd2173c08a87f91d923d0c02d408396ea007c2d6820d00e62ddc31080e70c4e3d0c002809700be38b478c8b791d6a032c23083870952367c0d08deb019e3e0c7828243046e0af46ff86710bae057c48e88970d1e008438e808282bf3854339825d02cd051e5ba801f0b5a08345b8807316ee188407386271e86001404b805f1c5a068c0c28f1916f23ad40658461070e12a46cf81a11bd6033c7c18f0511561abc44b868f028e090c15e86710bae00bc01080c1100e34b43f98ec8828f039c0028eb5019638b41068d9f03422dc40398deb019e22ac35788970d1e1fa45ba801f0b5a2ddc31086271e860c4478c8b7909520e1c3378461012e3e0c782806b03be168c08a8ec9100e016c01080c11e6234ac2f680cd02890436081800516ea0c444c98add021a18e424f8147098e20a45b741219bd6202409084fe822f07cc31840e7841a2dc456e89930fd20fd40d38185005902fe0c6828b0a6d017e188807e808f268c073814c803f063c1068b7115ae0fd44d187e90f06057c0d28247134e07440e98881158e00145bb811703de060c00c801f003a05941c7841d017e232402386cf0776017c3b08755128207d20c1cb73031e2dc456b83f516ea1fa456381e9000a060c0c58005063e28ac4df842d16f1062e51b87550ebe)))) (q (q (ReplayFast.packedGroup 6 0xc5b7800b16e6011c3c48b788027002c0018b6f00261e245bc401396e62aec023400b80061c545b74009803e25fc05788670e7a044c0104003800a000c5ba800706222dcc081800916ee025c31086ab00fa091c033849f02ea246c08281bf16f10026002800300122dcc3d78b75000e38b47a18dff1bd61e1c29480cd1f26002c12381930322079c48e88970492004c312800d0cb1004e002800702ea0c440198f03002e006c2ae8f830d56189c04585ad09a6133c05d811904c23ad434781f702160302005c00316e61ebc2a381750206126c24f86250b5a144a004cb730f5e05d408181af008e126c2d685470c4a144a001c3a700120174009800b04ca000c00a8a4909c5000e5bc8005001609945ba800900062dcc00981fb019a06cc092814d021a054c49c811f02720cac1c18ac301e203dc41a4015800a2dd45b9814d02b6017a005c00500122dd40098b73003a2de412b81b3029a047a004c00316e6004c4438b75000e0e9c2308dff002a04447648029100e38b46f58db3001607b40138d9f03421fc445682491336173c5b88f831e8600245bc860b032a05ba014ceb5000600545b887e9002609844c9800c802b00544d38013005a00145b9888716ea05dc1888103001a00a432c85a102aa189434e402d800a38b47a18015134e000c5b98013005a221c5ba800706163e4c6f58db303da3e0c1d38ec9019a37fc00c8135007e014c01b80971e062924006893909c616841fa81dd1a5a0b8c3748781028602d40f08add112e039406040218ed2047200ac005007209f400a8005006e0e9c0298003002600b45ba8177019a0c4407d894500761f2c4c982cf03ba003402682e304d2081200ac005007238b47a1800316e6004c4438b75000e05dc6f58db303da002c7c183a71d920c440818dff02aa20243938029123a225c0ea899b002a00145ba803902aa2dcc0bb8311020600a40c281a3132605c200aceb50b3211844038f03004200540924037800a014c5b9801316ea033408180371492068c0c2800d0212049446381af0f3e04bc0964039800a004c5b9888716ea00e401e854500c100f60028b7516e6040c2d685b3011600da01dc31f118500264bf80430e7a002405f8768805b004c5b9802d02b600f4016800516ea001c1218b73002618940b98311011609cc0bc8b71032e066408c815b029a00ea01ec1250cb100ee31886f10e8e1d0c26e87dd16f100b65bc8dff0076367c0d080790006004c5b983a70f5e3e0c71684611d922dd400380271e3200f4123824102a61f9c15e8f93034606141858f43005a2dcc081815903660232016c5ef009e07544cd8045067a22d401683a70822231c097402d812601540168eb4808b37fc0d08079074e004c0018044807b00145ba8007019a0c0401d8b711b3e068445581111b663c6401e404f800a2dd40038deb1b3e068406783a71bfe225c088891d00ba19cc132805e808b3d0c1858f9308ae07544cd806d005a042a01ec00300262dcc3d7830b1f2638b46ff81a100f207541d3899b1f0611847648b75000e3d0c0ca80e700aa3ad41348993001900ee002801316e61ebc5ba80cd062200f402281770b42003c2d9803b16ea2dcc081824707a2118a01dc497065e0eb41be881f0f9e17ca00ac1b31e35000e002801316ea000c0e281370382054a007c005095e04ea001cb750026000c0be8b730146040c37d871b001e004c001817d0e3603cc0f28b78801f0694046400380262dd403280050076004c5ba80cd062221841a580030c92003c00a804f00d20ebc0958abb099901a600283af0076004c0018b75019a0c44430834b0c92003c00a804f16e6040c1fb81910256053426640658382054a027c00516e616341d7806f069a0e1c7818b75019a0c44430834b066e3b240708461000e37ac6d981ed1c5a3ad46ff86730122247423488970586042c3d980830b561f1c1ca8f431c5a2dd40038deb16e6040c6ff80bf094e1da4696825b0f02173c3fc860b00b601a200ac0050b1a0ebc01d8b750026033418888610696000c324800f069a0e1c78180c31d9203842308f43000e37ac6d981ed1c5a028c75a80271bfe01dc1f180150e4e19cc07e8045123a367c44b81a1021622ac04185cf0ff2182c30681130ed2096c5bc8f1900b6095c69688dd02422144281850703f20b5a007c005000e0c4404f4003800a2dd4066831110c20d2c1d7858d0076001c02784af00d6001401d800f16ea001c02784a90622033417e818100ca218419b83af01860df41e28149011611a4001800509520d2c19b8015010e0b0c22587b3089e08d41198304800705540298071000a0ebc01d80c302aa071c0018b7900262dcc081844f089a08d4165823101c616ac16487c7019223941ca893680e3112c0ff811b0aee1052035c09f0699013e002803b1d6a3b240078e2d16ea001c6f58db303da028c06888ad112e201c23080e1009e2de46ff85cf03020334032831110c20d2c1d78f430b1a04f403b8015017203f403582b90c1620441a6805b010a018c3b48f8304b6124c0c3406f822a14fa01dcb7501461fa40028b75012a004c066831116e60ebc01d807100ea24d44a4824700dd01c61d7803b16ea028c04a807100262dcc08189c503c6029a01dc09500262dcc04485b1084a06443e3839516f206ac01d409596e6) (q (ReplayFast.packedGroup 5 0x56001800516de08dc1888007103a0d2413e80250201003e0028b7500121b740668a310dfe2dba005c003000a2dd41888009046e1d944308b6f0dba1e245bc40099346006c5bb8009008e06bc0a68185118e210c5bc400996f2001400d8f03001e264c4ce8ec900160c2c2dd8b75134e26944d180151f0611840708eb51c5a2dd40038deb1b6607b43288897100e3e4c7a180a50142002200ac0050622036c2de8015031e07c4215816d0c5e018c00b834c801f000c0028b7502ba002c2da85ab134e001c11b83110b1a15cc4c985770ade003c06a835308d2037c06e80770f5205a41de401b800a000c5ba8007012e002c4d382370622264c254862100660d0c234838713160a8c02c8671069a20742cf84fd00232fbc2dc8010801726740054015820600d2009c003000a12a435486c08017001400189a5001625645bc89a300f6264c4d38b75000e08dc1888017002a2ddc7818013000600144d389a51326002c5bc89a300f600545bb8f031f263b240708f1908ae24345ba8959002e001c6f582371c5a03343b280b103ce194444b80e5017e007400180050f8e0e3c5ba834116f208dc02e86c9031a02a4047841505460aa4020802b0972006a00ecf43014a1da4017846b00420122009cb6f1a56299c009800500063b247168b75000e37ac37480cf0ca2225c07280bf01c23c645bc8457121a149435c8f430dba1da4235801d029e18340178781021e0cfc6cf81ad0061007600180051f2608dc1888007111a01240c3858d0ed600a41a640138026007404581630a9e13d427b82728053142c04c40218c1a053a00ec0050006001c11b83110b4a004c020808080371ecc2d24015800a000c5ba8b7912b201ec00b8007046e0c442548621070e00cc1a1867107d2015c27b854e80171c6c002800301da3b244c980e11d6a268c2308f1916f2269c5ba80071bd608dc716800b008e005425485250d723d0c5bb8f03116a115c4868b6f1a5a03343b281e70ca2225c07280bf0ed211ac00b86c90f0200bc7c9860b00b6012200ac00b008e2dd400a8017800a000c20f841d0842108c00382370622057449082650c4a187430b849d06661ccc1d240158016264c4d3815b16ea004e0028003046e0c44003815d0cea16942d980410a9e24840d486250ecd002e001800513262de44d385ad0a9e002c0398003000a2dd40ae854f000e08dc18884230842107c1328921015a076c0d481750c3a012c1ca83ef07e21ccc31a835b013a10a43eb81288017000c0028b75000e08dc1888469103a159402084230d721692001cb7300062dbc0058013003e00540c28b79016e1e240838b7a802b) (ReplayFast.packedGroup 4 0x258425f81fd036a2032000cf1916f200040048b75001a000c00284a916f22dd40038097001208dc188818f0016000c002800916f21d945b78a670c61002e00583f50d56168c49d8ad7040605940ab837b018e0ef408b400d801e000c0028f4316ea001c11b83430952057403b801f0622025c03f82bd002200342b54011800a000c75a80cb1c5a2dd40038deb0622025c11b88271b3e06840678651112e1a3c1a184a902ba01dc1858f93003e0e1c01986211f0611840ef85cd0b5a13cc40e80eb071e3b2442e805508b200bc20089d8801f00140018007046e025c188846905460d0c0ae8265070e00cc2548059002619c427b84fd0b3e2074008854e8017001400f83f508ea080a000c00500062dd40038097001208dc188846905060a34005801f0002034c0188023002e01445bc4001800a000c5ba8237000e025c18884690506002c00f828d05120a3c4138b71068618840ae8009001e1fa400c800500062dd411b8007012e0c442348283051a003c5bc800b003e00240008015016e299c4ed89d502621cb451e4015800a000c5ba8311000e025c11b882716e2002c3f48343001200542548004802b00542a281408033036413180b308ba006400f80b713aa138a00cc01500320efc10385bd071e03fa00bc0050012049c524831f1475))) (q (ReplayFast.packedGroup 3 0x7b400686af112e3e4c7648f4300022ddc78180e10216003c3d78f830181003e7818e2d16ea001c6f58db303da1abc44b810b1e8600bc0028b771d920384781808308c23ad47c9860d0c16044c3b4825b00b60122006c00116ee002407a8d2d0e2a1bc2001c0090c6200140018b75063e00345bc8a6716de033434689cd0d0602ac208400d863e00345338b78801b001400185bb16ea2dbc4df868d0476070c34185b30722076a005c003000a1d945b7800116ee00240288b78800300140018b790002002400581bd0eca097c5b7400b800a000c5ba8001000e025c0048237062205743108033104e2dc43f48add0d4a) (q (ReplayFast.packedGroup 1 0x2c7c98ec91e8600045bb8f030012009c185800503a61f2c7c18d2d036a09a46d088dd02c225940604005800a002c001830b1c5a2dd40038deb1b66) (ReplayFast.packedGroup 0 0xe9c5ba80071bd6000c6d981ed1c5a00340f086af112e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080400000400800020000000000400a00440a0000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080400000400800020000000000400a00440a0000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080400000400800020000000000400a00440a0000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 79, 86, 90, 101, 103, 114, 157, 175, 186, 210, 219, 230, 235, 250] 0x4000840080400000400800020000000000400a00440a0000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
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
