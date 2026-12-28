import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1646c1298)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742a84d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2b7)) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da39471865)) (.fork (leaf 0x13e2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021c434851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114a27)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19e31c61847)) (.fork (leaf 0xe21a433849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14e8ec)) (leaf 0x1722dc4c839)) (.fork (leaf 0x10915f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4e899) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15587a)) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19431825) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16626c49883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61cc31853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1d239464869)) (.fork (leaf 0x17a2844e88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a86d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14d86a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13623445883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da374688cd)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c23827) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x153876)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023846e8a1)) (.fork (leaf 0x1a224446889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x5702e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1706d929e)) (leaf 0x1f22e45a839)) (.fork (leaf 0xce19431843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c63867)) (.fork (leaf 0x17627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1b235469855)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a25449815) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043f861) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1656c3298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1942682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2bf)) (leaf 0x18e31461883)) (.fork (leaf 0xd219c31827) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x152874)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1d439833) (leaf 0x12589a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1141a1) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1101c7)) (.fork (leaf 0xf21a433829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4d81b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x1762dc59893) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(start h 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14f86e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10218428821) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x123816))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11a804))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3a473867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e636c69893)) (.fork (leaf 0xee19c2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x185703604)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ca19431825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c2344678cd)) (.fork (leaf 0xe618c29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d452825) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 60 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x168eca592)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d857) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15626c45883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1aa334628c3)) (.fork (leaf 0xee19c31827) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x129822))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x154878)) (leaf 0x1822f45a89d)) (.fork (leaf 0x10c163) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d639c728e3)) (.fork (leaf 0x340580a012223846010) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744d81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23646b899)) (.fork (leaf 0x104a07) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1736df2a0)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd619431823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x10c16f) (leaf 0x124818))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f821) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba35462855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e2d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742681d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2bb)) (leaf 0x2023045e8a1)) (.fork (leaf 0xee1a433863) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc32855) (leaf 0x128820))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1776e72a2)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1c61ac33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11018f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c4778d1)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21c434867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12c828))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x5)) (.fork (leaf 0x1e62d459893) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16c6d129c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842f851) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844f89d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1161f7)) (.fork (leaf 0x1da2f45688d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x184f022aa)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61ec39853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1422744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1686c9590)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b84f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba3446684d)) (.fork (leaf 0x10c16d) (leaf 0xced96242))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da39452865)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17def42a6)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x105163) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xa611421803) (leaf 0x202384688a1)) (.fork (leaf 0x1a228448889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x5b036)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 52 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1508f0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c48821) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e434839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1578fe)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12789e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1101a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1b634c6585b)) (.fork (leaf 0x20220438841) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x19222424809)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x165ec4298)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b42682d) (leaf 0x121892))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19631c61883)) (.fork (leaf 0xde1a433847) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1c619c31823) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61d439863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10914b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x4e01c)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16f6d729e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c32863) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x10d1d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456831) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1568fc)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2022043f87d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2e45b837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1696cb594)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ca354628c3)) (.fork (leaf 0xce18c23827) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1816fb2a8)) (leaf 0x17a2d45689d)) (.fork (leaf 0xda19431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a625449883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0x12681c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c64859)) (.fork (leaf 0x10a17b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x610a212422843084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619431823) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3446788f)) (.fork (leaf 0x1021c437831) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844e899) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2b3)) (leaf 0x118a2f)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d2394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e234467851)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a453889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d633c6584b)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1d638c658ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1646c1580)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13224444809) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be2844f897) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2b9)) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea394718c5)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x176ee65ca)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be35c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c434831) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e460881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16bed029c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4e891) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1558fa)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1d432863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1686c929a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15623445883) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba3446688d)) (.fork (leaf 0x10a16d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da39462865)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1538f6)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023846c8d1)) (.fork (leaf 0x16228448889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a232462889)) (.fork (leaf 0x104169) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x5a034)) (.fork (leaf 0x1e62ec59893) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x150870)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xce19431823) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844f891) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15787e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219422825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1da1b43284d) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be27c4d897) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x63e)) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1528f4)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x116a2b)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023c4688b1)) (.fork (leaf 0x14e29451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1131c7)) (.fork (leaf 0x1d21e434867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(finish h)⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14f8ee)) (leaf 0x1722d454839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10e1dd)) (.fork (leaf 0x19a2744888d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844f899) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ee1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b454831) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15687c)) (leaf 0x10f1bd)) (.fork (leaf 0xda1a432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1696cb29a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21bc3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc33857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b45582d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1548f8)) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b432863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e639c728e3)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23646b8c9)) (.fork (leaf 0x10617b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x173ee02a0)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe619431843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c43786d) (leaf 0x124898))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844e899) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219c32849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762d4598a3) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x18ff1862e)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1b432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x103145) (leaf 0x1e63ac71863)) (.fork (leaf 0x16a2744a815) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x164ec2582)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2bd)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c31847) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1776e75cc)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1d439863) (leaf 0x12581a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1101a1) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x85)) (.fork (leaf 0x1762dc598a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 51 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x16ced229c)) (leaf 0x1822e45a839)) (.fork (leaf 0x1021842f821) (leaf 0xba15426845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce19c23827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1181f7)) (.fork (leaf 0x17a2b44682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1857032aa)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19431845) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d639471863)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1161e9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11620c05803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x168eca29a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x115197) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e6f52a6)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x10a163) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61dc39863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d232462889)) (.fork (leaf 0xf61b435863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c6a899)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x6604c)) (.fork (leaf 0x16a2cc52895) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x172ede2a0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xd619431843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0x11b806))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ba35462895)) (.fork (leaf 0x1021e42c839) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1171a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742a81d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba344668c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023846e8d1)) (.fork (leaf 0x14224446889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4f01e)) (.fork (leaf 0x1e62dc59893) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16fed829e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4c821) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1181c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b2354698c5)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622b448831) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1a432825) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ba2744681d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12222408809)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14e86c)) (leaf 0x1722dc54839)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2444688b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce19c31847) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x181efc2a8)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0x12689c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2402803004003004)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1518f2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446784f)) (.fork (leaf 0x1021c436869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de39c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023fc778df)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2b5)) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca19422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d2394718a5)) (.fork (leaf 0x117195) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x420740c815)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 2 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c21c9c2490b710e3e2b98bd8871b0ab415381ea87172f44093852102e90d6615b8358870f049c2544385841e1d6c3c687528703086c60f821686ff0ecc1d781f282f305e45e8437390ae217c5f2436f92ba32044b043698b0a15c21b3c42f0af50d8e37c8bcc86c316742b7435f93aa275c0fb435b8dfa2f321acc2b103d50d3e3398306868f16742cf880886872f542d0809303a50cfe2d0856e865f22945678a9a8657262c4c781ee863f15bc189c35306a207aa188c5870fbd0c365e684090613020c06d4307979a102404380da860b0d1c1a281ea852f262414b4303862a0c6c0f942fda0f6422a13cc2791d750bde13c8eb885eb09e475b42e584f23ad2171c2791d65093e1278dd085c3093c6e742df849e373216dc24f1b950b5e1278dc884a7094c6e142d384a63702166c2531b7d0b2e1298dbc8593094c6dd425784ae3692163c2571b450b1612b8da08587095c6cf42c184ae367215fc00b1b290af61398d42857709cc6a042b984e634fa151c2731a790a8612c8d2084bf097c688429f84be343a132c2651a0509ee1328d0084ab33cc13d825519c90a7613d8ce085372f2c4634299978e19f2087cbc5021d01465e48050852f28d44fc4295869a07aa149c7310e662f92142c04f17a10a06101866f132a199a13cceaf00023ac20bac17517a109ae041807c84bb346468d825b8cf62f4a04ac693012a2f5212bcd99041e366a129cdb71b7204a60948bd084a3369c6088da8849f37141198dc6849b361c6c28d5d181a357a005c00b1ae6360a005c28104a209cc6a2826d1a6e09ac693825f1a2e0974127825304ae096c126800b2112421c653400b801632d2126c24d1985096e12d8ccc84af095c66d425384a633aa127c24f19f5097612e8d0884a309cc136825904be09946ac8d5b1a92350c6998d351a56348c6888d0304f209541288ce319ca337c669812b19a109e6679827919dd0a06139826d04b235bc6b88d5d1abe09f46aa8d431a6a348468c8c031a3509f66af8d5d1a8e30246a4427b84f6333c0fc8cd084f7094466942798e122f3a139cd39045e34ea136c25904d6349212cc26d04e6096412a825119ea33dc6778ce319ca337c669811b19a109ce1328d0484db097c689426b84d6099412e8d0684d7097c68a426599fa000c67f425f9a16080c686425d849e096467c424f84a6093c674425384ae094c66c425784b6095c665425b84b609748439085194909760058cb284b709346604259849e0954673424f84a6093c66b425384ae094c664425784ae09648429083194509660058cb084af093465f4255849e094466a424f84a6093c663425384a609548419081194109560058cae84a7093465e4251849e3314128825320fe41f464e4253801632aa128c24d1971093e1278251210241fc64f4251801632b2127ccbb049b2f2465b400b978a32a2004c009189e002a125c009189a002a124c0091896002a123c0091892002a122c0091882002a003c009184a002a002c00517ea001a119c00517e6001a117c00517e2001a001c00517de001a000c00117da000a107c00117d6000a101c00117d2000a0fcc00117ce000a0fbcbcb178e2f820f9cbc9178a2f7a0f7cbc717962f720f5cbc517922f6a0f3cbb9001507965d7800a83c32d1400541cd94a2002a0e5c8db000d072646c8006838f235c00341c591aa001a0e1c8d3000d07064688006837f233c00341bd911a000a0ddc88b000506e64448002836f221400541b58f0e001a0d9c783000d06c63c08006835f1dfc003419d8efa001a0cdc751000506663a7800282cf1a9400341638d46001a0abc6a1000d055634e800682a71a6c00341518d32001a0a7c66500050536330800282871974001413f8cae001a09ec655000d04ee32880068273193c00341378c9a001a09ac649000d04ce323800682631864001412f8c2e000a096c613000504ae30880028237183c0014119800e18340024117800e182c0024115800e18240024113800e181c002410b800e18140024107800e180c00241018006180400040ff800617fc00040fd800617f400040fb800617ec00040f9800617e400040f7800617dc00040ed8bd20022073c5e30011035e2d9800881ab16c400440d38a860022068c5410011033e29f8008819b10a400440cb884a0022064c2a30009031e1508004817f0a7c00240b3853a0012058c29b000902be14c8004815b0a5c00240ab852a0012054c2930009029e12d8000814b095c00040a384960022050c2490011027e1238008813b04ec002409b8272001204cc1370009025e09a8004811b04cc002408b82620012044c12b00090206080800080f703fc000407981f6000203bc0f9000101d6058800480e702bc0024071815a0012037c0ab000901ae054800480d3029c0024067814a0012032c0a30009018e050800480c3027c002405f80f2000202ec0750001016e039800080b301bc000405580d60012029c0690009012e03380048063018c002402f80c20012016c05d000900ae02d8004805300c40004027805e0002012c02d0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x13d4777427984f20b2c28a8e9e859713e475642c385ee0b0c28a8e9c858713e475542a385ea0a8c28a8e9a854713e4754429f85ca0a7c28a8e98853f13e4753429d853a0b7c1328daf05990a766e98dd884f709ec16d82cb058636b213dcdd31bad097615184db04ba0a7c13d829d09f913263b48bd2898f29245e744b39022205440b8813098e22e40fb863d12ba1274264431f97b2166c18f4433800223cc45f88908213166c2594103841e10cc084810287bb2f6419c858507ba307c2bc45a387ba2f62249c1f90925117e101809300f911765658acd08be11722cfc20301060cec03e4595841e048c081443988722f3a1f3c20307cd0fce1f98bce847f08e411f435597b20d5419f42818d9a1ef4140459380de01841d1406380c601cc1d14591979a1bdc62d835a8b1727ec6338a028ae72f642bc8c1f0ae510de21b8bce8adf15bc5ec45898af22f622c3c80b17a916064038bd48afb1f8c5e9457b8fc22f4a2bbc7e717a515d64048bd48ae320145ea4007800e221a2b6c0011121091e1238b4c849309245d8424b8496179206fc0df179915ae37a8bcc8acf1bdc5e64565845e1aaa130c00104c1158e107810288570914215455f84661e222aec20300f9036606c8bcc81c7038c5e640db81b62f3206ec0dd179903860708bcc85d30ba45eb403383f200ca0bdc17b17a10b9e1738bd6854b0014152417782ee2f42036c00300d91566107875283af075c5ea41d983b22f520eac1d517a9076e0ed8bd485e30bc45eb42ef85de2f5a175c2eb17ad15561258bba801300245e045538fbe2f4a2a7c57117b1152e38c8bce8a93080c33345458e3a2f3a2a1c713179d150638d8bce8a7f1c545e742c58e2e2f3a15cc0090bd5099616282b91b1e36441268bcf1ae635e46b182650a7b351c3658d48857335cc15c444d9ede11347b8453b8b52049c1394535979a213433c83628a532f4408e818302fd149e4f189e717c913f627e8cf085730ae46be44ed89da413a292c4ed2099097612e8d1c89b7136c696452397ae010402a82ea8a3b2f4c40a87e2863b3c8418e8f228a33396440c8e5a8a2f2f4c40987610fcd02c65eb82e901620baa28ace9504723a4a289ce671cd2396472d8e4d18423912288c80317a90bb61768bd689670a3c259450b824e12c2283c641179d141658c84c082fb05f45e8436186c22f62280c5a903a513fe29484ea88ef1e343c981ee847308e45ea887b179d0ec61118214857f088c10a82bb835a06ac0f542a18d221c4a13ec7950f2e07ba139c52f08ed09b60fc861a84b32f4c3f38c6d0fc5095e3af87de84a72f543b78813100d09464ca899103dd093e1d883ad17c503164fe8c8d13f1002e12884ff049e094c12f8db504ae0aec150800b04b209b41398d951b2e09f415f8d491a8e361c6c28d191a3603143688bcc857f348469a82bf1a92361c6958701179d0afe6a18d311a82355c6b58d731afd0a861508d51057e09346b342bb857e093415d8d6b1b02002c6cb44ff9ba63772128cdef1bda13fc1288dde89ff097c6d882d305c20b1e6e98dda84bf0b1c27f82b91b02097c15d8d6c89ff364c15c8d731af90ae612f8d691ace09f4132c2551a99097e12a82a11aa5095615c84ff0a02097c13284fd04a9140612e8d1e89ff136c69744fd979e33b43208cee89f33a840038ea289ef3b6c0028edc89eb3ba44818eea89e32f3c7d48a491f5513be5eb901f0a1e4082276d04b08de4122274d06b049641b215ed073001241d215dc2a11aae0af426d826d1a650a8615d84e904ba0a82274c4db1a61097668c8d1b04ba021c5e644e59d9e0a4476641d383a62f52271c7670fbd137608f818302f9136e69480951a55135e78d8f2f1e623c847918f1518723c3226ac33704ce0df2268c1f7045e07ca0dfc1c1037e2a5a134c001055e09a2264c97b17c9131e4ac89630c7a12740fb897317c912764b8849c84d309a413044c19612322c58144bb8fca2f4a256c7670fc912764bb81f68933072c0e18a9a89271abc311861a86630cc45eb44919ffa13147ff448d953a31f454f44858fba2f4a240c333065207ca23fc09103e50a561a4829483bb07745ea447b8aea2f6223cc39f015a0e9223bc28f095111d65318a6503dd11ce0028ae109a111be5c18bd288db2f3c38b815308d71c8c0fb44698df62f32233c8f511f607ba0f3c1cd036e079c5f24465816a02e40f5446388a2113c0f54153979e1c5c0a9871288c3062c5e8445f8e821d0c5f2445d95a22b345658acf03ee1cec39e8be488b73ff45698ffe88b3299c5804457850e12ec22ac4b3182a12b21eec33907b9114e5168a3917c911364f089dd03ed1116609817a888729c453781ee8883382c710443d98ae1c721fec42f07f910ee5e8817f182a05e221cc6d30dba1c5a21bc15102ae1c6221ad033048e40d2214cc1b04290eae11a83aa884f3dbc1da8f70884b0ce42ba4095812a2f3a211cf451ead10867db82451f710ffe82a83fe883f10fc2b7441b987a15da200c80d17a90f561ea905e87ff0f5482e43fd8b0a15e21fbcbd10942125c0bd43f38da61b7438c43e78d5a199a1eec5850ae50f6e7fe84bf1ffd0f5e4ef8be487ab4164124905a87a72f3c3898c610e290f463c88b088757068c109417f82fe2f421cec6b3147627f21ccc167036207da1cac4af1862) (ReplayFast.packedGroup 6 0x1c0614582608dff099c5eb440b88162f5a37ec03b00651bee5e7869107a501fe047807e8df31cb43958be48def18f45e74167895212c4143809d03e50556348880e82a3054412a815502ce14fa37ac8950ad905460ab81510a7d065e70281971c0d1bce72c881f1cb519de5e988150cee0952376cf4f04f73d8c7bc425597a615ec634857c849b0954126827a8dd3021430a46e59e023c52371ce050f56381a370cffd15c63ffa017c0df005e036a36fce050316381a1e0cf6f07823dc236dc1f30c2a00f432946d99fba3fc236bce2f1c6d1ae623b86b88aeb39644108e5a833b15d40ce85108dab0a3425446d38a622f420cfc19f034207aa368c223042d1aee7f483db0bea3fd480486888d731d542ac46b5898e0dbc31e8bce8d4f2044353465997aa204c32c46af810e19e406d46ad9b0e361407580f103e51aae1468454836706cc25d46a98a362f8a353c81717c91a967b38f7c80ff01fc2ae46a39efa3e42350cebd04ee3afa34fc8b712c51a763af81ee8d3711dc58146999fc21a5e7fa90088d2b231459d896287970f2c0f94693a05214c4815468989e2136c1ea85b9058e0ffc170467f826e04f429f467d902a07da33dc8150ac919c611d8be28cdb205434485748ccf2f3c39086870a95199634685488cc71c8c1cc4221844208c41c041638aa6058c25d4661979a1c8433983628c8f191c5ea40e18b422f5205bc0b7017607aa038cbd501220754038806b01c1197e59a8b0f161510ce44f84328cbb2f5c27d804305d1075e0eb8c1303b1196e05b80bb0c2d19663b785868caf2cf400446558346190a329c15b181e0582328c0b10c2a056a314c0950a8503ce07a80f317c516465e6845d0c6a18a42c8464f812a150a326c897116215b2225c44b17b1071e54f81c7153118ce3b2857a853318cc14c464b94ba297c0f7464990961e4442346478d0a2054322c40118de15d2315ca5d0c55190e05e86108c8300c402580e08c6f06340c9837e8c6b2b3c56881f68c67021c318c25b179918be5ea81db180a0772222cbd1088a05e2316c79116322c32315c89d0865189e13382608c4b0a3413043fd87fa2f62311c07900ee15ba310c847034621cc5ea461d97b216842b781a98352069c0f5461397ae00ec309461b8306061c1bf46198242158a30bc449088e07aa30ac183030e07ca309cbd704ea14241744611846a088c10e45058f221412307c0390065183635f85488c1722f42b6460988162f5a303c4271ef918165e680e318020372301c08501bd18062728f648bff3d2c7b245fd9e963d7a2eccf271e79170677e8f1089f33bf478b44f589f213d22dbce5f1ce516d672f8e788b6713bc72445b19c6639222d7ce331c9d0b5e16b8e2085830b046fe45ad9bc637f228ac2c11bed13de6f18df689cb13942db8f4c89cb0b8c2da8f3e85c70b2c28a8f2885970a7c27b8f12853f139414f82cb05c63b12272c4e51dfd0a7e2d2829f0b663a2a2d2c5790b6239d22bcc4fd0b5e398227ec4ef0b5a392a277c4ef0b4a38d2277c2d70af2388a16bc2c909fa3832164c2c105ae37e2135c20300260c1413542c185920b046f2407d840602d404181a100f91346199897512fe0ca426844ed90fa19fa274cbb51191090e5d98a2a8483090c12040578486015a269c5d909a5095612a85c084f709546bc827b09de3632164c255059213a46bd4435886a13b22ddc4350b7513c627885ba8bf73fec80745f99ff2403a2fbcffb201917d67fc900c8be73f4c7f345f19fa63f922f7cf9505e917b67b68f828bd73dac7c145e99eda3e022f3cf6b1f0117967a28f588bc73c7479945e19e3e3cca2efcf1d1e69177678f8f348bb70b7c78442799cfe09e22ebce8104f1175672b8e6a8ba7395473545cb9cae39b22e4ce291c7d171e7158e408017002c70c45c38016385a2e0cd79059109562e082551a9d17066a58d64857b418c15e42e1a0c20af2169d06320cd0b1e830906684bf097c700429d84be37fa005c25f0016380a132c29d1bcd097e2e082c705c20b4c132825f1b65170614e8dea8b7b0a746f442bda0ca0af21ead05707a913b682384ec8b7741142764525a08614922dcd0410a4910d680e843489e3406c21a44dba02e136a17bd01305ed0bd67d382f485cb3e9417244219f4610842788fb0884310847df45b79e7616d679285159e1e13de2728efa85bf3b2c16f42db9d920b6a166cec7059913d676182ca89cb0b8c27a84f71d82139476844f789ee3b7a27ac4f51dd909e6748827885873a3c16142a39d1a0a8a27cce89053d0b8e2d982e309f23a1c28a8e9689f313e475245b39ce216c672e85af9c8e16b671885a59c3e15e670484fd9bea0b5e1608de08593362c13d42c189de13f416b82c91b56362416044fd9ba63752277cd7709d3352c6b0425d99be097217eccdd04b90af617e82bd09d241c215ec2bd20f10bf617e84ef09d241ba277c2bd20ed10d621a903109de409a21ac4352075136e26d902f09de409226dc43520710bde17b902d09de408a17bc435206d0bd617a84f11f690bd62108fc285cb0b942788fb285cb10847e042df85be0b942728ed885cb13dc77342df89ea3bd216dc2db05be139476b42df89ee3b9216dc4f51de50b3616682db09ca3b5216dc4f71dc50b3627a8ef085970b2c16684e51da50b3627b8ee08597))) (q (ReplayFast.packedGroup 6 0x3c12210c4210f050b967c982e48f83030444146cb8d962f3a116cbd310ca08b45e646c98d922f3a310c7c10f22212c310486f82162202325c8b50c9520ce07f88328e371c6c5e947fb909a219410b46b5882e1ad2396c6b110de1c94162443394ba10ca32ac5d10ca91a0e3de866f0c19183e15b860e8a171674285426b801a09aa1a2c447068919964d0866488bf25d4240897f0d1110c67fe8fff09221fea1a6c0b90e590d263da86690d0615220d0c1a101820d3422f426988620d241468268912302ac06384aa8d031ef434086690c1918ae4c8862a911f09dc5e388aa8b5b13d42d6488d847221cc1c0488b94221acc4ff46038c062f322b8c57117a9222648088ff03dd1a8e3518fe0910f3e441724033809e00ca442c50d0495220e06181ea910318d43b28a9a90ff1d7c2ac487d97b2174423d487b8ba22012407cbd3101e154a435c5bd0be121a677c8f00866320b41988be290c3240447f87c68c5b296459d862c90b73de442cc7831f1a108242acad91ffd0e5e1cb8f5a83af075c5ea4851979a0d8c62884688f8f1f243e381ee908726e44dd8a988ed3008400f86ad179a1dcc5e7474b9faa3f747fb85fb09e20f543a583ff0b721da426d483d91ee28ec4fc483996f61552351c5631ece1a8c172483591ee2012198cf2106623c8a325c64b112e15b2419c475106322742b6482d9e463c841968bd690573c8461c8f22904f23fc13e469f946a1a7a412cbcf1476150a410c79514e22c0240fca3b1422281240ec16117f6057a3dbc7ff03de23fc4fc46b78f6e35243c3468f8d6e19ac3da868e90371d9c58c8a98901f31cc24240bf817e07ca406cbd51c861464405ce4d1cc5202626d86998ac61a62403d00909b5137626e8bd0900b280c63189f8900712a405784b08a2f2f4c42e851690032f4c40982548fff26744d081ee8d1f26843478548868b0d14380c267054e1c02289ce690a26390c72647fd8432301c10946f383d6119401945758de615d40fb47fb89962f8a3fcca1113f51fce72c877b1cb51fbe111815a8fd72f5c1768c2705d5148e2028be2816302c429181f28fcf158c7f047e5984e0de23f1c52109511b3e36786cd03dd1f862648a968fbf0e9461683a284ef09dc5eb47dd86fa30041bb47db848a2f92288c8730a2118c642686790ad5021e04386308faf13ec3e747d58e8a000c0f947d3953631ac55047d193d218d400183bd03e51f3e02181588f9b048c25447cb918615b23e2cbd7081219723e1c277113a0dd23dfc2390b0d1ee6264815c8f6f1b2c5e747ab9e1a3cb43d3cef90b811d4e5eb80430a060ba2332c6c10cc906963a981a517a901a606d806901b911ae390846a8f4b0564046815a8f3f2f3c1628c5d0a811e765eb826f05e11e6e19b828d0c4d1e3e47b874c8f17024c2cf4789807605623c3cd7304991d3651d86c713f11a4e5e8811f030605ea344c23303ed0bf617e8ff70bf61da434442658d2637cc5e88ddf0dbe09946fd8e0e8d770bf435d45ef85fa1a222dec74d0bdd0bde17e82f688431d3421044f58d2616f214fc6a109e9097634986a104ba0a7c78b42cd8d420b322bcc69304ba15e473c42db8d420b6a2edc6a10bb50a76349829c8f0b1a4c13242c184ba1a4c160425f8d26097a272c25d0d421a4c2728f5e85971a4c350825d059516ce349825d0b6513f6349825d09f90b8e12e86930d420b8c79e451584ba1a4c28a45a58d2609742d2474f84ba1a4c2bc8e7285af1a4c12e82d685931a4c12e82c8849b1a4c12e824c89df1a4c12e84ef1c9d172600585c88b8f002c2e346018d261a8412e860089e30bf4278443585fa10d22ddc2fd0b75136e17e84da8be71d3c2f945f18e9e17c2172c74d05c90bd63a68f9705e91e0e3a78fce8ac71d3c7e84125824a158a018c1590062057a3c0c12703b51dfe2898e2d1c6d1df65878b1517c91dee417882b03ed1de65e987b10eef205412c44d19e4213447914775855e0ad40f547739b0e1ca46c246ed9e8e109c37641d597aa16a409381d48edb08d410c4769a012402c22d8fe91fe11d8e45281f68ec33ff43a28ffe8ebb09743498df305ad1d6e30483fb14010c6618b831917c51d6651a8a048c7318e430f826c8eaf2f4411a812702f91d561ea85b907fe1d2a2b8c57118e614423a9c7b917a51d4636586b30c09170e44e8a9880171a4c2e1800b0dbe37c2005c29d00151d3e7e2844b1f8d1a4e6d384c91b510bf63498bd084bb2f5c17e804704b91a863508bd68e9b3e6c7cc840a8e9741a415e47498d821a2c2a4451f8a3e13aa3a3cbcd0172088c01b80da87fb2f642cd83fc8e8b2b8c57081f68a6314c42908b04881b100c2068be28827104c1f845938c120fe42c540e38b26018c0714743812a1a441d14741898e28dc1d4473d8a621484585473b94762f3a399cbcf0e631b0436281ee8cdb19b45ea472d806e00ca095c60907f2280208dc12b0236150a09ac54b026a150a12dc25b0cf20dea2b3cc590acd1cae392872717c91c765e787210d0a151238dc71318b218ca236cbcf03ee18f42364719979e1c84342854a806b00d402480328e2f1484275471582e605c425843e78d160f9a319cbd3102618ca389cbd310261d9425d470f918a2b22386cbd1024e25844b185070a6205d2383cbd1009e2f44297812702e906c62a981b10af9) (q (ReplayFast.packedGroup 6 0x2f424a9cffd12a63ffa34fc9750d3d27267a88f63084e3de2114c22902b521fe3b8887e938f1afc0f7863f04d927161a583fb017a0fc2346c1ef0d071a3434149c38b8217624dfc0bd0d9620f45e749bd92ea257a4ddcbd707f60ba24dcc46712d1138e5e98b8109c507b672c81ed1cb522d65e78a430d22152a37ac8b50de90cfe1a5833e935f08e43fe49a98ece203a4d3c8f7134b28ec500413982720d8a4d1c67904af2e0412b499f97b2166c312899b857615ba4ccca110ad5057601d86fd02de05724c9c4670c172274531860a931b22743054987878207cc1decf6f077a3dc2004ca4500111d664c48758930b1c64236497f822611b2495c8a5125507060e0895e8d6b25fc35a4983946e281240fc8f7103d25964b28362930318fc3cf495f92be315c4b1497397021c6a496c21f046208621f3c7b507cd231e4ba81f69147262451a8a008f0f205440986a712e607da2dcc5b907fd1aee50889890d6628dc5004637931228dc445453d8a7a1e1a17ec63708420bf435d88c68e9718dc3a548a18c6e0bf23aec92d0a7a1d722f7c6370bdd176645085d884bb24b429e88a304b915e629e892d0af1179645085e48847228421142c18a7a0b02272c8a10a7a24b445184e48b6714f449685b289fb14f449684fc85c714f4450892d05c5145629e85148b4b14f449685a48e9f14f4496874e85af14f449682d6859314f4164424d8a7a0932220c92d088113be496853d09dd172649685c8801724b40058e291c811806450892d0a7a228c30043d58c6e0f521ffc63707fd25e64508f4092ef24b4713496f925a38924b6c8a11e8525ae23388328eb323dc3ac443d887a152a4b4ca4312cf18fc4ac467d902619f24b2c40b05d11d6650886bd0eb1257635e884692b72f3c3588a430cce11b2165c92d114214f416585d9125e0b8a3aac6370b761d524a9c8cf045e1d124a8c04301b11f862648a9b192a1f824a7cb190f222c0a4a6c8e102b525261bf87428f9f2f5c4708b190f9d251651d894391ee27f24a0c92d0a7a145436f8440927f16c42dac5b5054524ee4708b02927330cc173493790e619263d8864880e700ac025843a80a701cc02980be8573107415c493597aa049c31749319262084410680b5017224d204cc09d0132058249acbd90c2e0ce42b7493397ae142417349318b362f62497c82b1e1918de82885ab20a5171e4968e270b8d144e7298512831f18dc0c7824e836706d40d941ed903207b45ea43998aa60e642be492d9c36069470e477f97aa3914728877e922f2f6448b856e8fd7012c0f9431b80820c6c3f548f98fce3fd2479c8f311f207ba495cacf154124a62e0833b8b6e0a7a03ec093067601f21d3c3a7180a0ea20f4ce5903d2396a086c10d02b91cde6c38d850e721cdc5f2492783de1ffc2b649258a7a2f3c6b987730591248e3c3853d8a7a2f3a464ce391c9a2322212c5a108492486128858a923f1e0c78c491d910e202248dc1eb1233024c1cf4917988a11ea48ac7bb0f7a07ba489c69113a524463e0841711a51f3630b828f0f99165630b8594921f1e542ac490d88d20d8c4288047045a0562344c3bd13ca1a22485c4c9101d242679084811e45241e79784d71e423c8c4658f0112ea1fcc482c2a31cc639da481cf2108be3c8a47ec09b03e523c603d81d291df21647ee48ed8e6220f2475c6ed10b123a650888e88d4313e435043018a0e0c044ac48838a3a220a037c37500de0df2474c67913790a8e45182a2853f228c14f42c391460b0a2ebc8a30bad09e645182788597228c16542e391460b8a40fc6b3103d239e0f9837f04de0dea472c76508d516a62d488e381220e8a344c68903e523862878bd68ef723843bd88130c5d23860fb877b102a18ba13fc27f04c1237e59d8b0a91bb141c027873b12b9236e11a82128dd30df41bc826f0dd123662bf8583113d022e1478109011612a2125c5830495235e5e6803d0c0907460e381b503ed073e0e881cf02e9235602e805f03a5019e1d48067073d234e1fa833507e12346358884d108d1b5e73385130a321b5a3dfc21708521efa467c4cd099e07ca466c77b17a51ebe70287af1c0d232e790897f1e4523267328e2d0b61231e7ea8fdc8fab133c3ea48c1810e15ea3eac4cd0fa922de3698b3b070d148e208852291571564094877117a214bc254429791ee0a5a454c52f070d229e5e882350715228e742822d1d05097e12f8df31bf5228679c833d1e6d1cd6397873503ed05360a6819b03dd0c263488134815b02a4056837a81930324059837a816f2f340f580b706111b0e04280d900e60dea1c3c59d070d1afe35f86c303dd227e0c4818517c5226e5858c71160122666ef85ad1c1e384436f8df109ed225605e8223085310a410b47f984a21fe2449cb9d0011220e0d881f6910321cc358854a90cb1ac442343d793b20f5a2a2cbcf10e21c942a2449381f6124a37dcbcf14861bea0cac0790f81063e0c7819506fd124e23b84928d433cac18e87aa8d372c6434d45d596f209222e5c5d50b96396472d8e511c8a308472145f392022c0a2f8cbcf1ae614f412645bd827a04dc2a045638b7a158a17ac2f50ac50b3617a85f085470a8c166429d853a384a12fc25f1c29158e2b185f28843158c7f142df88423dd47c742db85b61a8416f8f0a90970b6c783478385b6) (ReplayFast.packedGroup 6 0x25da12fc25f12ed0b0e73e82c290ff38444b7486f8552244241ac98b13190c6e18d8bd6884b10945ec483391022f3a249c0f709251e7608a886e8ea703ec419474f932a289a396ca5f10fd0f9e33583e685df1cb45e7410f8992043a0a6c13102990a7e177829e8a231dc428846a19b0e361453386ac8a232f54348851084af095c5e946978e9e0a7a340cf7d1ec628ba321c86b1efa278a318c8f7160118963d888468b8f074c03281da8b6f132440e45799cc616d2076c0ed11910a8e2bc82a28b0318c45e6453d97aa1dc43d985808a6f28d434a4479918a26e222fc3ed13ad110609781ee87df28d441a43e18bea1a5a1efc4410b5d0d5e1ab82be85ef28d447b887a85df38b43a74281a00a136c17b427b854e2762132c27b05c90906132896e839722644b7416f9e5a25e2015c02b17b102ee5e6804304460372015c6d30056295a038c4c90af500ae0e5853d00562f440b78c15179e1e5c5e9824117ae010c29b83fb0696166c36988f7103e02ec14083e107be26ec4ea88e11616112c23a86250d02187437e817311ba01c422f428191ee02ec5e88bcf103e1e5c5eb804307f60d2c2cd8bd307de11d410182810d0202541cf84790522257c111806908be1854177816107d6188c3ba43ef91ee2f443cb8bd717a60d2c2cd8b0b11c226ec1f582b5055e0fbc419829112321e7430b81a70c32188a1f7cbd104fa080c14082350eea02540d381d281770d2c32d83ef01760fb4312861c8a7b2f540b7c24117ae00ac3698a5717a223dc02181cb07f62f4c5c089bf044620dc357880f121613245858161089605bc51f45378a5e2f4221ac5d113890a6e3cb896b04f909065e6881f179d072e015878f179d03b65348e62817f0a4414d40a197a237cc36f82ca80ab01541d440578eea1bf2015c02b17b101461528614805702fc2e8802b0346014440f8bce80a32f343218bd080572f3c0158bd7017e09041a586d3103e2f3405e822307f6010c06e8057035606b43ba83810c4a1d4c37980ed02e6014202bc5d1179a02f4111821480a302840e5402b979e111c05f84490f822f5c12085d10da6207c5e6822307f6010c06e8435035a0aec3ba834d137a1d4c283802b01da05cc29b805700a110d62e8844708921f04111821487ff0ea43a184c707a509062978bd0817f02fc5e8823503462f3c120883d179a1b2c111821a817f377c3c2825f0b8e25dc7168e3b0b9639bc13c8bd317aa14647218e511cce39ec16182db1df21e0c5278f0d1e32177421a853d113225bc71b8e4d120e25b42f2880d1cee0a8c7808d5f17ae02fc1ff80431f0a3d6c8088bd11be6287436f85b1179e35cc2db8a27053e1a842e089790e5e3d544e48f6710b217b4303888705ea1cfc17e903e8e7f2f3c11188f70da6307c4df883d04361b140b6847513a61fba292cd871b0a2884356443584822f3a1ffcbcd04822f3a17bc43505ee0f5429282d307fe0af2171c2e30bb2361c6c287691e423c8c39f845e949f14bc5e840bf949e02fc2e881a314da190c5e84a6d979e207c5e640bf949e068c5e78a6d17ae010c11186d311ee26fc41e86c10d8a110c58588e1017e056a536cbcf04822f32527ca4f17ae29b405e85d1092e2f443688173147d29b65e6881f179d28fe2e8834b0b3615bc0d581ad147e1dd437e899e949f293c5e74a2d940e28b45014a4f97aa29b45388a4e8e5f3be45eb85d905c63c847918d871b0a1da4397845e949f088c5e98a270da620f44df88f70d8a110c5858bd711c2010c527821694e3088c5e98a270da6307c41e89bf11ee1b142218b0b17ae2384021821b149f293c5e84a6d84822f32535c6470cb207da534c5191c89299e002873494c3194c0b084c9153126f63fe838101720aea29cc8b91379015e02b853880b7016c06d4a5b91ee290252bc8f7148108a60c2822894ab10847fa490b844620dc48587ce938b105c15489c494a71a9c12c4a338d4e28cc2594a51817a010c3688a4f82da1fba526c1a3084921fe3d9887e918f3c8479188cb118d090650882408d433be43508bd68ad718f43cf4139827215aa525cbd11be61b7c27e4a1d9bbe2f446f986df143920ae23283b08f5725e441587aa877f02f41d843b99e2a289211fcf6f1ee20ee41df8be2839708fc29b41c183960702524ce7b0585291e7fe88cf1ffd26ee5eb8043137502fe10d816d17a101560338055017d2916707896e94832c1464a8b00947f03043e0891b8eea18923cec29512350c5618a879c945f221c7bc87e710b21d2a48cc353123128ae04881de944f19bc3a44a259e5625e2511c0430fdd28861198734943f0a4c31a4a1d89ee11023a4c7b50e91286618a82a4942f185440e455f8ede2b443b288130abd2856435888713a12836470848c9413110471c49f7979e35cc3b984ee93eb11042d849f386fe11fa344cf6f1ee20f043444929925217624f8c5b7053e170448185d893d33c0c78a468993d21a224f6c5b1067527ae79589791e9d090635989a6847f08fc120853893c31f9c81f89e088ff0ea41d2828308fd279e73b82a28b6735745e68bcf1ae61dcc2d949e59ece17b4303886b13c7221c2fa87e713c33fd480489dd89b61d524eac9d517ad2766144826093af0f6417449d585e22fec17749d391c22c2a2d2c5a5053d27462fa87e70d2f1a5c2f749cd8a42)))) (q (q (ReplayFast.packedGroup 6 0x3de47fa885920123f741404851823a07ca340cf011e5e1a023e3c89f02f919c6118867085c3297417041bd837a1f1a346c69117a9138e33c84e28b4f169c15c46438a82319429f419190a62192059c19103e502a605980a88bdb132c2628be2815302a4255418d831a2f8a26bcf0109ae3c6c44085dd1ece17942f686428d033c543404675852215b2195c32b0d19164636f8a448117166c045445d8b22117433a885090ab21547fe48cb88de2a6231cc63903dd18b647b862c8b3316645f148a181de01b2406cacb159a287a405c59905711fee28385428f9b2f542ce812703a51e065ea859d0f011f2e40589e689ff13ec27f4681944a1a02150c8730541004e2cd80128f4f105c1f8472f9c5a38dc3e58bd28db7128c7f446458d8e25122efca1d119115d678685e30bbe3c8479188cb1e3225d43c185750be3398c16145ef91c2296458545d9923607aa288cbd5174214422d9c27d0e5a07ba270c8371601046e4228b00805709f45328475179e21cc08d40278da6009c4e6802b08fb26444ca833384fa295a17ec04307f6037217bc64517a900ae0158bd885c72f3c439898484d3006c00c801d0db5098679785e484af16cc0aec33b0a322f4a013cbd7004e2f642e88e6f17aa2f4c28c8e431bbe1e1412f8e2d1c7639447338a4917a21b7c013815d1be637ec5228e37101a279c42585f1143a246478184d70016174c16d8f1b0bba17944c48c8d0a5e3c3478a825717b2166c21783dc84af09847ea852f11ee3c347c28bd9183e40fc7ad84e1202239bc36f8ddf11323d9c2f6860710d6221c3f3874b10b2272477c85c10bb23c8479188cb0666254c4888fe914b22c2c4708257179a35741ce8d7505c509863d3816e84af088c5118bcf02da28ec4b8821a82bb0bdc5ec402797ae39bc5e886df1bbe248c2d68a451c8626ec50e88c913ce2464781852f1e1a3c5447b8bd50f0a097c71e8e510dae292442584d70016172c16d8f1b0bba17945e985191c5a37cc81f89891eb6265c4eb901104d2009c7ea8ef90b8205bc44c8f670bda181c166815d17b2294436888e102e62c2c2258a3e82bb2f346ae815d17a619e45ec8997092e12942518a3f04c206940b981f901861fec12b415d9fd22f3c6b9872f13920b943f382fd1fea278c2fd815c84d339bc5e886df1bbe248c2d68a451c8626ec50e88c913ce2464781852f1e1a3c545ea878504be38f472886d71492212c26b800b0b960b6c78d85dd0bca38b42d88bd30a3237cc81f89891eb6265c4eb90111f0a3be42e0816f11323d9c2f68607110e0bd41fe8fd50fce22847ee8859139217647908f23119625d4199895313ba3fa425181a504d22f4c2ec8f231e4225d4465867d170214647168e6f0dbe377c1118bcf1ae61cbc6af86790e3615ec26884c913c909a65e68d5d1ae60b8a0aecf211e46232c3e685ee804f2f642cd842f0a12245c1348a3f0b1206ac15d87c1004e11f40ae49e5830620724f1cbcf1ae61dcc272842705bd27767868f1509ae3c6c2ee85e51eb63be44b58899084e3d9c2f386071429276631e82930f3d1b4605e86d093af14845e849718d96031212bc25704a11e1e4b8878693a7001433e4261835a06ac15d877504c11a067ea88811ece17ac4358680938f38dc40649c590b217047bc85d90bfd26ee0158bd89233390c48c8bd485a71a1420042bd85a60af24dcc84d12b922565088894934b1a2c2a145b58b6a29a415149a39ef20b924c9c7c1075526364e482e48d3b1a74407497990963c624bbca3d112525be62f840092db1d7c54c48958d662692015c9cd00550d5e00283568f9716bc07642e1913a1f2a163c2c705c11ee63dc8552906b1c6c4c246fb901a279a34fcd870e6a361208dcbcf0d22290c08d89c68947128c24b856e8a9f311c2a7460b97a61eec42689a28853298c41a434d849a13da17fcf2f11010bee1a5896c842f18dc6af413180860fec06d402b826200ac369834d17a61a0c5e7413192de0bdc098842905ee25bc098821717ae010c5e98223017a0fec35782ff01ba2e04369802b179e1a445218bd10da208540b68239034a06b40d5881d0c661dd426489d50af623dc17d4429912a2f5217dc69f052f2f3c39a867d0c7a14fa10bc0bd17ae0fec17d413197a625bc11182f7137e085c2148bd5179e00ac14b86d311ee29040988bd700861d3c5e884750e7a05b428787ee86af19f42bd40f39b0e03cc6c242ff80561d6417f434d8e7e296a17fc96f04462f5c369802b05ee2f4c1f780bd11ee290430583b1112a085c0d681ab17aa08e43ba89bb11c22c2c5328bcf0df60f9c22042fb8552275417d82ff07e20d341ab48d18f6223424b7cbcd103e2f3a4b6c59b0add25ae512816f119617043f9833a92332f4c716851913d90bde27082f6922322644f2490b9ed23df2483cb9f00110a067f8828091bb2e7c32b42f78ba20bda3e6d0090666254a17bc2f70f1e2f3a39fc795132609f217bc02b0ba20a5c17b8bcd17ae010c5e88bcf0d821cfa374cffd0faa3ffa361c345061a07aa340cf4f0d01192e210874b1fea0f6c80485fb13b9176e20486e88027004c00787cc8baf1b0c5e645958356004c2ca40ff81f603fc32542db8bae0b6a13cc27905b50f562eb85da85a70f5416942c787aa0b1a2f2c96d0bc922664b68f54910325b47a9429d853a) (q (ReplayFast.packedGroup 6 0x1945534ab98082061c0ad4aa1824e141c495838b14811f4e3f087d3154223840ac493992722f420eec21103ba08345ec859b06a504de09b8962956f21343bc4a678d1e09f44dc419d97aa21cc348819c927314bc0ba42e992720ba20aac87302a924ee5ec859d06a5136622584d9127528c613e8a8085d3238453e82e883bb07745e949fb979e1c9c518854a9257141c369817491cb2a846368a9c90ef27f464889fa8c631d9c3d441dd83ba2f3405c80b50c2e2f620eecbd903ba112c1068209087e2f3c0d38bd117aa0174093802502ea1b4c31841dd83ba1e5c3ca87ff07dd1cb63ff83ee8c4b38b42da45478f2a1cb20eec0c10186185c5ec4195817a1b240fe86630c4a0564052819482bf141c162409b84de2752004cb9b10ee2ce40044081970224ac472848c80f70d04106820903fa099c13787c100f201ec040803102be07742a3809b14cd017630b805d0f990da61b4842f17b12a0659d863094ff069c5ea496591ee03120c8c7910321243604383768ccb0dfc1bb4369842208345ec833906d10d9e2c2836689e713cc38b419383262f8a222c0eb010a0362046c18f08890226046808902fd189633189648b4f2f440c3876a874319ac33242f9921a2f5a096cbcd142221342c086250e9e04b43ca892083b32f54181809103b2078c03a83190b4e107417c83a0928323dc540426d920209b23f7cdf317a22f346ae877312810aae21f82aa8c97221c42c82f50c950ca61948bd682a7021453f403d83e6185401e87ee827b054c162813d03ed21964328bd494bf297c0ad4227844e087255ac92f1449260e78a87f3944a260c79141ed83da1fca559cff50bee278a0f0c95903c2258226bcf47084e135a557cbcf14860a821b3c59b06cd107e2cd841e8fe714643f98bd5000607a40f94a5b94b2206a4d7ca5b135e15c23f5c09d0fd500ce05c8039006505fe5e8817d17fa05fa556cbcf0d2228dc43986c70a952aae348853e9017171440549c78f222f4411a821a889b068c5e98e2d138d0d860f788bd124d039e0d2836081af113400183ca8147028c06b80e717c52aa614383af07452a9e220811f03e50aae27d82aa8a3f19f45e942ab8556147a49fcbd51c86146449f4aa5966a2cf43534a9582ca059a544c0050c292a1e40c8a6c950b13ec1ac871694db021c12c477997a619cc3bc4a298ece2c640e3491b97b21614217891a8c772f3411180de8c3f187c31d826c93db1574268468d979e08e411a868d0a8526ae59d8b00931f12840ba4983944a25ac4ba8f2091eb21642138f78885323d4214454f97b2153c23d496f8a0e1a4a483c5070e762562331c35b008e2f5a2a9c57d0aa6198c5e745998b1e166223fc5a108fd045608b81150d3e2f3a47ec22d109a085214ec29d1c0a097c3c28ddf1832381a35ccbcd17ae102451445d9867a26aa015ca6300550fae41383ea888b11145e845b58b6a2f4a14ac2950bb10a8e16b82a281fb03f435c42d785ae27b2468c2d714d911e607b84788bdf260c5e842fd85fa2f32150c2a1179d13fe15584fe883713ec2f7413182622f3217dc2fb17b1069e43988d0824b11240d3812486a72f6420d856e80ff0d4c0d680b500fd161e5ea896f0b0d190e3218bce906321e44834683931e1a0a2cac00f0b290f2e1e58f6e8f171e5c5e9827d122a19ac188461d803a0064059455d8046007c0594501808605621f5c79704fa1e54128883087cb08e443981d2833f0fac1f2819f17b2168423d846f17ae0ad4157861d17a20fb45e98617012615743c58087179a236c42688fd0f6208d428048fd97a6049c11a857d0a0220640ef419f833e0ad45eb419f833e0abc5eb48f180d21852040c08111e1219e119844c88bb11745e64851826a07da220c17d005a23f213fc8670aa9098e131827e83330664220437584ee0dd21e5cf7107820f2a343cbcf08d607dc34385408a3b14745e9476b809a05e214bc813052d1ae63b586b88a3b19cc28e4479967611e2222c44502fa01344284a839676296444d402d82fa00b40ba4a818d8e28ec0624a7f87660de253ec04317ad29ee27d8a2294f3020c1bd497790e62cfc4bb4a7793420fba53ac33704ce0dea539cb3b11ee226a538c291118a0e8a076c0ed17a529b64f689e694d32a8c14884bf08a900be017837e94cf07cc50ac06b1429297e30d85da94bb13243b3815e94b72f54439857094a3058c0d981f69237246c5ec4a4f97b2166c30b8572947f2f34042840301d20362517cbcd081201a2510c465144124864448920944f088c1c047e583d60e3401947c78f8e2f421bbc7e506ed285603a87e51429164627a8bd11be637ec2c846d79c6e1dfc72986d69443088c1c04951979a088c4a849a997a621744d44363979a19e45088362943f28d447b88c512b1285603a806b06ed27b649184f51bf6291471c84ef01da2f4a4f1d0090eab136c3aa49dd96322c0a4ebc18702cd27360c3803d14c11f8e5e78635101a18f416245df8bbe0b0a2dac4fd0b691a5e7228696832f10fc3f140b39c0a381c5e881970165194e32987a50fd527261bf87dc93770e9426389589307061c0268444821b0dfc30d810c8c973fa43254839941e20e24b8c6c70c49246e2ce838e8a032f540938500923326244c1462590e61892488c6c7126d219604987cc90a7108c2f342818fce) (ReplayFast.packedGroup 6 0x1d4035837a8bbb1b5c52441d183a2123208ec11d17a10f965e686bd07c9114607d80f714610c7e353845111b9022604489e480f73dbc7b883c1130e1f44001807a8023005c0088bd9088e0c7a2d5c03114762f3a2c0c8c3124d142e43383ca815f2f442858387015e0192125c2250b7e143412545538e9e284449044638bba17844978f18839735cc12681cb143a118a29cc57f0b062f8a27bca3b117e23cc4ac44df924613da26bc69114861c7a201c12712710f1604283c508060dea250c023003a2722226ce6f089a279a24dcdfb1489125e5e786bf134a07ba236c44d0585118e5e98e2d0e5e068c49f445f849e1f72228c8750d4d05f6016816702f9113e4cb834b0b151106011801d14310ffe0d1876c87272f8c2f6839287fb0ea41d184c70c9d0f964cc8bcc87b303740348652802714bc00943bd97b2166c21783dc84b713e412d43a58eca06d441488230efa2a7a1cfc8b3112e249a1b4ca1111450d0e50d88768603394473342f197b2166c19c857285df21dc4ff89a111110a8e5ec8339149d096e55a896a84132f6419c83fc83fb2f640d1893a83b32f3c51d8030837b13241884195882a0eb41d3419190da211a09cc71b0ef207da076c107027102065eb80b508ca0d64133865c806300c44988bcc80f70f041de86890c2a010440e815b0992283202ec37f11c6239a018cbd900f62f44018829103ba084410682090b36189c0708449092e1284283802502fa0c4c02e8bcf10e6186c1ff407b8422083403d8bd9087e189a03dc20d0422189c80881dd12622f347f480311eb60da47ea86c908962f6481f8449088e1f045e78ef9010201ec4398b190f22253c0c885f3037900c60ee803112622f347f48abf08963d6c1b48fd50d922f6481f843f0892111c80887c1179e3be4040887300f6253c430819080f72f3c4398bcd0e323be46ae892309ea097c00585911c7a172c6b987ef1c72144c1ea8df317a23fa46ef86df13ee03b416187831df22f3c3b98f851ae640fc4a081390ec201ec26b408183ba24c46ae892309ea097c00585911c7a172c2248447179e35cc3f78e390a260f5421f87c1179a1dcc7c290111be62f442258f5b06d23f54106820917aa391402e81271192009416181750f06120c4a085051ffa020426b4139821625fa070c497131d029e0c7876a814b09bc1524031979e2f4455f8031092e12840028bd9041a08240528abf094208240ee8abf17b2311c4398931092e127c5e6817d02ea0ce4283861b07fd02965ea862f0b42074c048844080630294053803117b22cec5e88abf0896083410486c9159224c424b849b179a05d40128ae500ba1dbc23540a592620da40528abf014e2cec5ec8ad102723be435b84f504be002c2c88e3d0b96112c1e88a1d1c72144c1ea8ddf0d3e3e140ee8f5b1faa084410682090d922f3423583391aba2f3471c8bd10dbe37cc81f8bd91ae627dc07682c30f06038428381750db60a8c71685b481c30f943cf80e08273083410486c909be1144227817508ca141c0128bcd08c611ac3cf8342814f128455f40a5957e2f6406080c30c2d02066ef86df0c4901ee71685b480632f640ee8031069616ac05e8bcd157e07f41f1807b10e62e2c5ce8081012a1fdc1cf83a50322029c3e0807917a204e45eb4081817a2f340618bd9157e0304231844b10661c94393877d157901ee5ec803101862afc060846308962f5c03d88f7129d01ee01880bd179a2f545e883d907da030c5ec8abf0182118c10681dd069616ac43e846f08960da4108820903fa2f4c42680810b0615fc59d88f71502106c42082ef008206545ea81fd014a01ec13787c1012201e450b419585e20c0429481d906fe14e412d855303290bbe5ea83d907da07f422f8651012201ea09cc61b103902065e6884d0d9228442c0867906c6198409c80470c6a1f4c040827711c2117a151d01108b6135c0b1cb3b08fa207a018c5ab17b22afc2258211041a082436481fd1f0a1adc27a825f001624c45e68d5d0ee62f5c77c82ef17aa00c45ec843f157d00c68088031179a031444589010c160942018cf47084e10945e98e2d08de213471d85cb15ce2bac58c8ddf03961b5c1ea8bd11be6287436f872f05861e0c151836908962f4c5e8884d08de07745ea86c9041207f408e878f150220fc42081630672132452e803113e6107420a88d882c71e2c0b181bb0f3a2a6c567846c85473c3459d88f70f1e2a0478c89590bba141c21185290f12391481f81dd1eb60da40dd879d1ae6134415186808f131e2c264878900b92bae2258abc95cf112c4708abd967623dc58542ef97b22afc21f8931179a357455f88f720222e745c586c91df21dcc35b84f504be002c7c2903f17b20da422d844b03ba3f54108820d041227f40628339129e2f446f98591143a282c71e8e390b96144c1ea8ae70db6128455e81751616141c177877c95cf1cbc16187831c5a1b7c6ef8f5b09ae35cc2da43d196320f42572c497094205d428383e494330dfc1378a1887cb2f3c1628541012a0f9220fc41f17b1189e5ec859b06a505fe1448626823b04740c1817e958b13240ac4ac184ce0a5255fc20d04222f642cd835295772b3c55d4145824218640a2817c867f0cfc5ec4abb95a22612174ca7d11c20ba45eb4181809a061c0c0406597aa049c01687810f9a))) (q (ReplayFast.packedGroup 6 0xb3c46c806e8a6b282445f44a794120f7a230c7b90817010c33143e5824e14bc0ba43b99e1a0ee21c5c59b085e16221adc7d110450cf671689f4866b2cd45898b0483ab221c3e888a282d32cec410413397022654128847512d9018603086bd14222f3c38288730e2214d45ea8bd911ee284435e865513f9011e021804707c9018647b8061067a0cd44028711179d0186030813307ea2f5a099c8f700c2102c35e89fd0e222f3a030cbd717b20e2c0ea81690306061c1ad813304722134030846f08c2129c4398bce894f05a411c8bd50b42068c2e344618c2a239c00280870afa220c3bd81a317a9075611c850702ea049c5ea8873179d01861c5861b04720de41be826f0c2a285403081d510e62f3a1e8c2750b0a0df21c5c2390a0e10ea1adcbd917ae20fc1c5835b07a2295c11c8af50c4a2f544398bce87a32384260435b9252129c35e884d07a2021c188876706b61c145e743d19252129c30d818b0716118435e8239109a0dec13b892707a2299464a863106b619ac444862517aa21cc5e743d1924e161423786bd109a141c1e8835b0fb22a6452b823915d218945ea8873179d0d6e188835b0992010c1118158925308e4283843a871720fc11c8507071629fc5e749278e0a2f3a253c61b0d7a21341bc85db010e0d6c3828bce88c320fc283823912462134253846f08c1129e536837888c308e44268259097619ac3af88890c4a2f544398bce87a308e41e8876716321b4c3d4846102f1129625284a702e9248e5e8861b0875244e2d58e6e845b2f4c5c0825904aa08b42bd45b18b620cec77c8bd7138627b4165490983da24a245fce4d110117867b385e91efa21ac44385e08e4f1c7c3254539917e04da22bcb3b143d0c9e2178456803b008c00e8b0b17ae238453e826f081208a41738325064e031c05584b50a5a14e439246cf94ae1e5c47b8021004628d43ff8a0313f2182436686cf08ea0d8445e8b0b04ee2f5c4b188e114fa1c9a483c7951605240639480f1179923ee0c3804d00d923ce2c7857f0ae51f2678087c891c72adc5e940df810e1bac06f42278b7e089a46fc46f05e1237678184f8895f08e44398212885b0adc21644ab8956311c25748cd8c120fd45004309979e28dc36388730611224e59c8892826304c45e648c988de153a45bcffd15be3ffa159c4fb056522ce4848bd69153098445085e491473df47b3882385fe208c450c92f1e29226601981ea85db2f5c18c82ec90ff03a421545ad8b5a21fc6f984de9117185445081f2910338b44408bd2910b27d46f9834c910324143d585191c8a27d2056c0c9015a12aa116c22d158921f65e780db01ca1ac4394840690db11bc23d408d811a2f42433cbcf1ae61dcc28a43af8dbe2912046c3b3075e02321ddc6df13e90ede30a83b70776227a430c26f0b9a0a9242bc59b1551212e07b88f312cd211e3d1877e849309244ef89db03ed1e1e3c3867c8f9728d44d089f883d32f4c33c8b811351017e77c8bd705fe208c2688f150aba07a47808a090f95016e02f805a849b093443f8df306991afe35f8a088bbb17242ee42798eba1e8c2e5830104f120a63ae87a30b961dfc13c42c18ed60b02411cf3111011fde79888988bcb3cc42f247ef9e5e2262231c84b08c51f464258f1a8f071e0c23147c98f063c6a161ce6505851eae73289e6853b0a7471d47a7853a38f2005c29d0015097e12f8e3a8f47097c71e475d84be002a2d7c75d0b5d16c63ae85b08f171d7471c45ad924616b227ac92309e9093612685ac8c4b2a845e84145828a2f421cfc39f03dd02be0578bd4802b005456045b58f62299a032c06517a10b5e16b862489ef2a9c5e844f3820213da044c08917a110b621684f289c7013c483436191e60d82220c2d70b6910f62718bd2836b06d45ea4315862a2f5a1b3c33906cd00ce156803281fb040407e4407887a2f3a125c40704950a0e141844084ff2c7450d827e8c1b1a2c3e4860c88f303e423c42e193160b82329c10b0ca51e2651b87ff14091cbe2c88ef88bbf09046f9829d0e5e248c50e43379be60a741208e3d066e390c18089230bbe0b6a2eec5cb0bb909e652482788bbb177413c45918b2237cc14e4591801638b471d85cb07aa164436b449391f6124a2c8c9230b211dae12684f48e5f38f471c8512892718fc2494717887e1c5a180cbd51c86146418045538f2e154a19bc00b1c7a172a0bfc33702fd1c2e44880a905cd02de15a80b68d2f02ac02a41038246040a098c2230261057627e815c881f3c3478a86b6855f361c39c8d84816f0fe41578043016d037e5e6840f01bd05760ae86968e131c2c38489588e4f12041734501845a13243d18500800f215c003465d916e2f420dacbd1046a068c32e41af835e06d420047258672272238fcf5b0dd9182e3058bd88db7266c5ec41918f6221240c84137826e2562364cbd50f6221cc32346bf8dbe2f4235bc7ab144917065ec834b10f905be512816f125e1702115c41104562212234cbcd08d204cc2a0428b851622a2344c1eb00761f92340cba11225023e30a808f074517361e483c3113d0ace15985cd09d5159e2d587a688d3159c234465d97a22f5429080ae8ca7046446644ad97a6217425645698ad215441bb46518da61484520462f88160fd44a2460b887e24ea2f0c7e7156501d647b88de80d7) (q (ReplayFast.packedGroup 6 0x2c541748a910f4a2ae425988c111cd071647287ff038a1a02159c43f0c4d007600e8bce83a710fc27f401d8c7a2f3c1b3801c815708d40e98b00813f1484159401d85f637cc62b8fd5179a13d428388f709fa377c12086df09be1e8c50485130156027c0e788e1084e3d6c5e68bd70dbe3fa47a3872f1df22f5472185191c9a088c2f885751572108c4a985e71c5a27d42bc86631ece3df4166801d0672107a00ed011003a3e1444387e707c240fa04fcbcd18ae073c47b80ab0b36116439e833909ea141c27e82410f4637cc6ef84df0dbe2824289875d0b962f5428c841f20222c2c49e8f23013e141c5eb859b05c60d4a04fcf85013d031e2968174803b2f3447080430446056c19c87a515720dfc2ed859b08b223dc20482e3018e1b4c2968c1511b200741a340c78b362f3411180c6868f28fc30a40c7979a24c410e8069152902ae28382fb11ee13f430588e10be62f345eb804311ee10245ea87b110e61a4406c841d000a09bc33e82e7068e161c05580c706a604a425582e30da619443ca86ce8c17315c5e6864911ee1b1c62b863f17ae141c20e859b0c4e1164171860a8c93073c5ea45f3979a315c0e744fd92222f542ce8459114e253a159c43f05651076348887312221ec45e68043087e13ec1a980d913a60d1a17dcbcd17ae102420e8bcd17ae102451b82fb11c22c641748a7d04de03640e78bd485f72f5c27e82fb0c9110762cd828f0be6238458c82e914fa09bc20e45f397ae13f42cd84590cb1107619c8bcd04461e9455c815b06fe07cc1d485db147e107446c412f825e17ca32cc94712ae2c2a06ccbcd0812088c0ad8615010a03640758aac8c931e3c4a389570a721b8a305c9f9120e1ffa17dcbd709fa251c4ab8b0b08960bea27ec43f09fd0c364118e4c839f00c4308409f92ae3c3428386930dbe357c6f984df06ce3f5419c84271eb63d1c5e6903f0c4e153c716858307be17c416d85e30846179c04f89f51c86073c6b988570d5a13f204fc86b12ae3c347f484271eb63d1c5e685070af225e417f8f671efa221c3f383e11ffa12240ba817b013e24c4111823b0dee0c322b3c745152d14e636687ca88b3112c1a9432b88520caa186cbcd0862254c07788d685c72f34021865b0892088c18682aa83431cd42a541258df2152a049cbd70346049c2ce81250f62039c4268507046a0d2c19f859503b20aac04981a1150e077a155c0570c2d074e28386d302e904960308bd503461674093823503a6171c5e7863f18ae00c4092814188ce094440f412581ce2f5c1fa8341046a049c2838529087608740ba824b029218540a081470a5a02c413781250b9a1dd402c837a81cf039c6f980610d7a192412087a70556018423380e70f6226e409785390d7a0ce42838127034608d449181750876232449d84950ff216a438d82e285570c04721845900c2119c07387b1137204bc29c88f70fb2109c7a38f5b1be6002c35e864904821e9c2e586df1bbe14647c282831fd221344aa83a31c860c041de8bd71df23f5481f82ab0e220f547168779202239342f88d7301da1e0c1a68761084627d42f3857910d61a8a22ccf0d08ce1ec44dc812f0a7223dc3ec84271e8e3d6c19c800b0b9614647c282831fd2213477c83d5077a3f5422c843f20221c4472685f10aea247c21185e710d640fc3bc85670dee1d822b3c3e10fce221c7be8f6705fe198c46381cb11921c6a22cc3390a722f5c6f9800b04821e9c2e58ef907aa109c2cd8f471eb61ec47c2884d11be40fc2ca83530ef21c6c0e5846d035a231c780866308c625e454288a91e2a3d9c2f49011144a3df439342e38c2a001417140e797aa068c093859d11ee0ce42b380e70c16210422c456791922f5409386bd00c2213428382350b8e074c21d80950c2a00145e78407128a18f436e83988a731ffc1f7445988b208d449543a3846a141c201425b8676096a141cbd700c214e419c859b14b2141c2b38bd50f62092c47b808f16760e8c21f849f01c20fdc55e823b031e2c545e7897718ae1d0c14143a39676166c19c859517aa1ec452c8627035a08145428923094a2af41d483a3162a131c04a8bcf11260a0e25982f6811f166c19c8595049616ac1a2828f0d12003436d848b01c20fdc141823b031e023a311c3450d11165631185948acf068c283823501c224ea29cc8bf0ef62f5c5ea87b100c22e8433686590f62119c4dc868f0b6a04bc4138a6f118616042b38b3b146a14e44b181c303ed22fe3bd8341034608d4093850702ea128a2eacb8b0ba9228e283812902f5220e1ef8880905b05bc7a743af9bf60eba32ccbd51742196229ace450a691a8e1f086630d45208e36f8a0885871dac42386df058520864208b008acf17441fa83410552159a1dcc93d12ae0ee23fcca3b179d1f6635e84670ff11ee616185190be11dee35e806108ce28d453b87b70c7e2f3a388ce2d1c6d0b0e50482c288cf1eec3ca89b880c301843d88bd5024e08e441d87bd0f76141c233865102e91c1651287f686eb2394237837486fb09bc2e6837c8dc72674199466b9e0218c21dccf2307710cf6268890885873914726833d058518c677c86308cc73c041ad46318afa260c37189f48afb3be45eb8f15130628944f689f4865718fc19542cf873e07da0c9cf6f1ee2142c1e783c7032501be790882d1166) (ReplayFast.packedGroup 6 0x2cec5ea8a5916162f5c08d8a7d060e132405d413194b213845858bd711c2046c53e8307037a0aca08dc2230f9d02ee52c8b8109c2203a023cbd5008e24445e7404797ae377c3c28bd5011e02ec12087a3060237cc2138e430a321d742e986df1eb6011c77c8f4707aa137c5048e4d0be215d421185e71e8e3be44268bd90672109c7c287b10a323c3481f90111eb638b447189f50af23c041348f151ece3df444382f5077a3f543f3874b10b21bb4512801b022e231c481867d0e361d941d9857708de2432086c2230219036658a86bd109a0ce43d882230f9e0acc264846f062212ec3758811102e114c4a140bb97b200c65e6822311ee2cec20d804302b2132419c87b114b2011c55e84e10cbe0acc58a846f062212ec1838811102e114c018404791ee2cec20d87b114b218ac23e80d909c2197c08d8333065227e43378a39008e1a9c116408f811e2f544888bce811f2f5c6ef878517b2166c0d885d11c5a097c180808f17aa238c1de8fd507ea109c1a586bd0b2a390c28c875d0ba61b7c7f48f0d207e40447ad8df3048238dc72685f105b62f3c6b9877310e628ec05d834d01da00c47a389f50ec215e4231826908463d9c2f38f7d059a0f843f382e50dda0b4c2d28d5d0086088c09883b3010a01fc53a80e50eea1bcc394815e8263238c7868903144a3c547808ef8817721cc0d38797028102de37c8564811f2f5c5e6804303620fec5ea87b1011e02f45ec8bcf10e6088c05d830700d2174411e88f714822cf459a8a3b12e21b1c424884f058a1ce43538be516f215ec31984c90e6a2a2440e408f97ae2f640d88bd5179a010c1fc87970f2a0d2c2cd87b102622f3c4398845106e02f42e8822304960c1c17e823d11ee165412c80b71022205c4098a3b11a6104c24b8543058a18a420c8a630fe21ce439a8aa9011e197c32b877d112e1a9c5be8a6082632f3402187970f2a2f640d8834b0b362f541288845107e02f42e88223026208f41838bcf06ca2094306874305220a6a19bcf0d0b6106c6808903f17aa390c28c83bd066e177c12086df1bbe37cc26f8a091c9a17c42138fd51f0a3d6c0d88941179d06c67a38e2d13ea15e423184230bce3be4048c86b1e1a3d1c7f48f5b04d23c047b38f151efa192c44386ed0fce28947fa8019022e17ec4a989e2800b1ac45eb841b06fe0cac04a809103e6239c002826f010e06c4235840b08c2190c17384c70d2d0cae53889ba865323dc516431f80b21a22175c0130d850b8e4a68a6085371e5414d42d39e063c5435b42b38086297a08cc6ed11dd008e72d86531cb1008601180211165045e083810b118d006e08b8119118d006600c801b116509a677c8662847b00745ec409f8812069448188c702a6204c23784ba80a31c9413780b2803b00740288507046a0f92047c89f11b2185404283cd06f101460288bd680ab40fc38f88590842027a028cbd5179e015400e808f06120142047c507011d043619c8409008614241e882690219017621b857a803b00740d1805c813f08243a5405d97ae23dc02a862d00ba2f5459d8a59179a010c20d8bcf0c7a1b2419c82230412056c0ac818b0c3613242af85db03ee11bc45c849912bd017611e805517ae2f543158a59013e114402e8bce847b25045e7420d9ffa3ffc42a876115be1be2102cdf31abe137c05089f50ed204544f841cf9abe2f3451287f31e423c8c4fa832912ea149428a419d86720dfc3ef4077902a0b4a02ac05517ad016e443903f13a101565e684090086007428388f7179e1b1c310863d039e015421f822300b601dc3eb4055979a0074111850700aa0b8c0ce41cf979a102402181a50ca2088c10281750252049c08f8bd510e605e4106818700d207cc002867d0b0e100404a833910ad07162228bcc833b2f34021840900b606ac05b879b0de501563ca8bcf0c7e3e143c787ff207e08247ad80551e8e00745e786c70c42072c397824109ea1e8c36f8ddf1be6137c504851308da118c21184270bce3f5443584271eb6404431e8f471fd2141c102843b030e254c1f087e7110e3df47b386631df104be21f8a8480ef01dc542405597ae007402a81a317a902ae1a2889880ab04bc5e7863d013e0d2c2cd80ab00aa1e54195412f92822f3a06cc84f162a20e200ec01d0c7a2f3a00ec01d179d01763a785b2803b01745e68bd7003a166c4a08c57013e0d2c02a81cf17a901565e68bd712820fec31f88f700861ec43a7891108ea088c055827d07d622c4148894b0cfa2c2c470815b0f4a0154357822c80ab0fb41f1805505d502ae3d88bcd044618fc3a78475122225041fd88f700862e043288971017a13044b780690d5e238428083570079017651b801d13121a0c3638bcd17ae010c47b89410c7e10a4195873f0eb6246404f891508ea1d7c483890f0446281c507865f11c204a405580bd17aa1abc18f822c803b007431e8bce80a32f545d085470f6229645e680430d92244451b819d0c6a07dc00288bb01b2238427d8509025e071200ecbcf003a2f345eb84090a0e0acc2ce805105662f3451b81ce80a30ce449d84250946122c24f80e107ee25bc11e81870c36236402e83a70b520dac065805085f724c430842b397ae00741598bcd06ce2964021840917aa1b243d889110c6a088c19c88c90fa609dc2eb8abd1676315c47b897711c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa200ecbd7008600145ec8bcf155a28dc111819d03ba092c5178507003a18142e2820b01ea10ec30a88d90b9a0ce42ed404f97aa100c032804f0351039e5ec819f01ce10fc0da40e7800a2f3c51b819d0b9e039c00e419f97b2067c5eb85cf03a506c61ba8a9e833f001447b8bcf0e9a067c0028bcf11ee1eec288879508ae08d4312419f88f21ffa0cecbcf0d8e0a8209cc7b117b20d042e8884d0d1e257423385b50f2e000453182bb073e232409c416383ba0ad437e85070541040e31e872309ad02b60d5810280b32f542ce812703521f3405780650c2e0164056409b97ae0fd404d415f9be6028414f8e591cb6008c4e1882f118d04c629785ee800b0014098843f17b105060bf889882630014290813117b2166c5eb84fb09d60ac415b83390db504c600285cf17b104b6074860280c7018c301411587661f52065c855116e0a4c10640318df638b471b401f8d4e175200cc0191206231c00f871308de1992002cbd9000a032c06c803112222f3a06cc01317aa14ec11a81a3088e1c1c43281ea81970504018c03117b2068c11a8339000a032c297828f0e0e21944058757032a236415140cb97b22f5c1258031000a2f3c36382350672168443983a30a5e0a3c405808d07f902467ad809080ab0c844454031800a00c45ec801317aa2f3c4398055044616ac5eb804308120d143f281ad0b3e020c04a887c8113047c04c84aa80ab01545ea8bcf10e61b1c1de8fd517b200c42cd8005051e3fa46ef87850eba146472185d30dbe40fc8088f5b179a357442687730b5a16ac6f987a309be0c045048e4d0be20b6c0448f47084e0ce4716877913ea15e423184230bce032c0528bd681973e14073886b07fa0ecc3748d7307c216943f38f0303a902265e685ab019602945eb405597aa2f3c002803117b2004c02a80890b8a082c5ec833910e61b1c2cd8005051e14bc2d384dd033a0dfc04a83a90e821fec20a817903622f5a049c04305d6013c15686fc811302244a08bce811317445ec405590e61b1c5ec859b000a0a3c29780550b56171410583390b4e13740ce837f07fa0ea4283841502f22f5c46c8345063e199202ac6c70ba204b2018c055000a2f545ec8bd7086a00c40498bd900aa00145eb843501122f52049cbd900aa00145eb843512822f3a044ca59167623dc03a865f0836036202acddf0f0a35742d687a306022f3c5e68773077a00145ea875d0a32390c2e986df012637cc7a384df141239342f882db00aa2f345e78005041607fc5eb808917b20ce45ea88730f621ac452c80050a5e0a3c2cd85a7033a0dfc04a874107fa0bdc4498833128e196440b865f022901565eb8ef90f06108c02a85791c5a27d202acfd50b5602947c284271eb6179c4358df30dbe377c02a8e2d026101562138f4720223d6c781835b1ece3df444380550d6e13e477c41319ae6169208acb150e55032e43981a708ce154a052c4170552234a049cbd5179a069c3cb887308ce213436387b10e9e0d8c1288a11104e09f42218723140a1bd433e870305ed0246303800b1ecd01ce7ad84270bcd011e16483ba80171fbc45087f6800b00140a0800a800b011c0058073179e058c5ec83390d622f5c52c884d024e2cec0d182350b4218bc04885d1012621b425188f7104200b426e80048123011c0058073179e2f6419c86b117ae049c59d82350c8a295c51d883f0122141c141892301c210ec25281750b8a16a41d382f10c2a123c46c80cb0149024642684390c9e0452039c047024e2f640d18bcd12620bec2e2804717b22f3432a88f7034608d4113822300162cec2d08a5917ae01d427088210836010c08d815b099200c42e38bcf076e250419c85db060e0c42018c03117ad002e0238bd9034608d42d0812711ee2f3c363800b126e057a005cbd9033e17445e78941077a37cc0058fd5084e3d1c7c2903f20223d6c6ef82410dbe1e143d185cb00e61dcc77c81311aba137c504851307aa35cc4fb87b90f06108c2f380911c5a1102098cbd9033e17445e78073109a1b1c51d8645008e1b9c3758115012a190c0308406822b049c0d182350b421f340ef87b110320962039cbd717b2011c11a819f03fe08445e785d112820ef46b98ddf0f0a09043d186df1be6357c26f8a090a262f347ea84271e8e3e147f48f0d207e40447ad872f008628bc3028e2d00e60f7c52387b90262110408a89030bc6108c2f3886b0bea1d548048ff50fce221c7be8f6705fe247c77c41b191b2176a0cfc04717b2068c2d081bd17ae011c11a8bd9034616840d88bcd0672076410e821f044a11ec5e786b1024e0b140cf857f0c5e234c209841905350b160d88d5d09ea377c2d687a3008e2f640d185a1179a0ce471686d70eba172c36f8df309be38dc1ef87b905b62f3c48b8fd50ee640fc8088f5b1f0a25047a38ef9084e1e0c21185e7012235cc220429b8d521f1a0decbd9067215bc22585048363011c5ec81a305f5057e3c885050ca2112c401806482832964282413188c609a421185e0817739147868f5b0a6a27d478089831e2a1fdc7b38606811f0ddc281824e808f011c5ea8911179d011e05d804717b2174404786bd17aa151c52c82831676295c228883f179e209451d868b09e6125a05dc04717b22f541a5808f16761ec45e680bd044623dc0988047179a02f447b8223011e) (q (ReplayFast.packedGroup 6 0xbc23286ab022a29d2017cbcf03462f5434588df0ece0ce40d2859b027a0a343558267099e00ba05fcbd7003a307c10488df0ece2c6454b8fff179e28ec47b80df013e3e147ea8f471c5a068c5ea81ad035606947f48e6f01563c3477c859100ce02fc00d81c3037e178c4b18df308462be414e83a720220c045248321089a13d419e40bf979e068c5ea81a5183e082446f80df0ece2c6454b81ab035a02ac033868b01ee28ec47b8a6314ca1cc444788ad09d203444df87ff028602fc2bd851f0c7a16f44b040d1979e28ec06f8a6314ca1cc446f809f01a220f2033ca3b11ee298c532873116321d9c23a8377092618fc03381c3037e2582033c88f0cfa22bc2bd84ed0532055c3cf402f805e0d242638a3700ce1f5206fcbd7179e28ec60f820911be206c3b38b19153e28a419c859b0b12068c5ea81ab034a037c0dd81af0f1a11dc399868b02860344188857b08ca217c40b851f0d5618f409a8ad9034106be58c8389098104ae5ea805d035e2142017c68b02560f9c105802f06f506863cf88790525018e03187d4827b068c5ea81a5179e0aec01c888d026a0ca206fc01d0346088c04f8f471c5a39bc77c8591073637cc14e830114920b0421189bf003a307c3c6879304120ce42cd858903be3be40d581ad01562f3c51d87671632237c54f8a291036160c7ea81a317aa06947f48221111a0e0411d833101be068c5ea888d1ae61dac7378e2d1be60a741808a491e1a102451d88f71f0a1d9c60f81a5000206e415d80390652042c3d7863d026e126c4b08afb089a04f433f880520221d44348806901de0c8206fc73303de27fc345874901be06bc0d0439b87122c642604389835a06ac60f812e8653294433e885d060e15ea179c1f90c3e1b6c3a286aa813f027c5eb41cf843a3f741638ff1041a402c26d41258d0a0492068c76703462f540d28bcf0d16050c111857b111a04d428f40cf8ec20ca202ec81500b9027e1fc801d017a307c10487671faa0ce42138f4703462f5428c8e2d1c8608940d681ab1fd22f3c73784350eea0d9c7868d730ed6097c1808a4905b60b0421180cf089610fc2a884470c2e40440a98039006a37cc3798a470a0e027c0d6861703f2154421f844b11ee2c643b3833903462f545e7839b07121f742b4827704de021c54e81f30746233c08f836109561e34068409f9eb6179c179823902d6381424d844d04d21a9416685f5043a0b1c10684db201223e44d18f631e9e0fdc3d08ef91ae63c0478a8a25039e027c359871c87ef23dc4ee42f3803a307c36840d18da62c1a067c01d0356307c0d680bd06720d9c20c83f90eea104c1048b190ece166c3cd858903be1b6c46f8583007208843798be307ee033c2f680d105e62a5a1fbc7150da10bce13b82f287e3107c02383eba022136a1f2c8f713550dde444837684a72f543b78253034a26ba1f1cbd50d961cc444687710ae10efe2e883be87c321c443c8be487a3298c2e143cf8d82082c0958746879b3f5436c43c98b1a162406a84548507215445b80cb17ca21c4203404784220a0a010ca250042011a14bc3070c0a0a5c2bd438b871602bc52040ef948e03bc21842af9ae60abc28a8d5f0d6627ea072c29701b9036e06d80e50d661ca445a43c7967a20c21e1ca430d8a18fc34640af8da602ba1d3c6c10f950e8e4d087488717112c4ee43778e6218e21b3c3fb06cd0dd609486d309610d9e3ba83f0864325e478080731e2a21ac51285f501220c82005c86900150d96454886886c715cc238845486af2c6447b835686b70f0c1e48be286af1cf405743478bea0caa02ac1f3009a0152172c9a305c90a062f48f4f10d6242c2ff85f5110e0a0219ec6df0935064e10682bc831b064c001818c85d708741754283841a0b1a120c2411ec621ac141833c82731b7c09c433d8bea221c4f0405b8bce1a94435805a86570874194d00905d70bac1634321843a221c17282c6863f201c10642fba0120af4175c4db04190b96404820c85bf1a9448e820c858b3f7414542c19df21e0a0c6cf6f1ee20f2c1e783c703190a9e7bc82de854310847fb429b8fce17da145c7e71fed0a0e7b48f7e84833d9c2f5423d8eba174a112c5c90ba5087e3ae85ca843b40fc2784211a07e16ea106d03f0b71082e043854882830e340a0404f8a5e013a0d8c48d036104c60988bd083ff1f7c19541eb8b0207ba02bc59517b1005e0068056802b005c00a40d981b22f4203bc07717a9077e19c88f283b30e2c5ec41d587ca2f4207cc0f91095074e0b184ee837b058c2d7417f854e05fa0b1c5ad0f1504e61608a44808f28943f9801b0a4a011a081c4230bd1007600e8bd90caa23dc0028a35003a2f545e786c710e606f45eb810302c604e20decbcf17aa1b1c002801d17b2174411e8aae8353133457084cf0679067e3f98e2d13e906464528ae1152d03d6552857a81cf215445b87db0861007600e8797000a1e543ff8a3511ee21144fc401d91ee0072030c617051607aa00ec0e7003a00145e786c710ee18245eb804314821b4c5ec8b3b17aa16740938235034602bc03284d90e15007647b801d000a1e543cb87ff146a21144fc401d8f62039c002801d0d7a21344dc81910446018443a88f701e9007600e8941179d03d6347834310ee1bbc50586eb04da11d45818b0f0f9e1df435384c916f2) (ReplayFast.packedGroup 6 0x2b541234067979e0074017859b067215bc2e8805114ca298c3b38df311da02fc7168e6f075e38dc1c786fb00ce11dc0a187a10621019e7868ef91e023c5400e8e6f005e38b405f825f0672166c2b785cf1be63fa43b388df0b8a16fc2d18fd5202217447c2822300a229945e78a6311da1cc451d88f713fa182403180b3075e1b5c5248f4704d202dc2ee82c108462c641c78531160a0cd459e80d100ce050c1d3831104aa20047ad8817118e079c512879f1e9e18f43b0824080cf29945318b190ece0ddc033856681a31aac258812308c902de40a82550cd2055c4c0847481672f3c51d801d017e38b412f84271e8e39bc110821b111a08d402e8301075e29242ee8e3705821bec21182690bd221ac04f85f5043a0af410684db201223e444386a51eb60f0c3ff409f8dd204b42184051805e0ce42cd856f0b9e23dc44d809f005e0ce42cd856f0b9e23dc44d8b3d0cbe2c6446f85a30ece2a7c0e3881b179e28ec1c780510d9626fc0dd869b02860c4412a885f0cfa07944ec405184462f3c4468bd7005e166c2d18fd5003a0ce42b785d11f0a109c7a380bf1c5a097c73785cf1be6088c1d785dd163213044e3830114920b042118e370df609a42f4886b03be16fc2e282210662237c40d827711ee1cf45e78a3b1e1a40447f4840900a23be47808f15144a3d3c485888711f217e410e82bd041a136c80486e9078a10c204fcbd5046a02ba031c6eb135101465ea822f102a054403b84ad04aa228c09480870c82059a01cc775082500be0d18bd5179e018c3c98039089611d43a7802e8073018c3c6879316321d9c0d18bd50b362f3c01c874f1702094423b888907a222743a9842f14d101267ad82de80732f5c7a3801d1cde068c71680bf04be0c045248bd50a32390c11282db0582108c05980df013e3e140d5844708ca10fc808842f1faa06b430b85510672109c0318df30ece307c0d28fe9081200e40a980510936113413485e910d6012400e8e6f034638b405f825f060229246f9849b089a09a401c8409179e28ec47b8339084e1e343c9876717aa06943528f5b0d221ffc05b847706c20e7c3e18a8b010e088c2bd89a9111a0392024c88711f217e410e82c7041a136c8048ffd0dd2291c2448483099a2054024802d02f607c43f5834f0c0a21742bb40b78d221a3c1e74051867210240a9861d0aba0142059c0df013e3e1421f9011085e154419c84271e8e37cc58c8767003a068c71680bf04be0c045ea85191c8608947378a4905b606b40d58c1f1fd22f3c472827709421f741da83b30166126c2268463084602dc0558bd6816f2a7c5be8b791ffe3f5478682690bd221ac2fa821d058e083426d900911f2221c352890b1eb63d3c34883c717ae10240d880871df23c0478a8a251e423c8c08b890312fa1e1c05b406383462f540d58c1f034a166c5e7806301fa1d3c5c0867701a2112c5318a6508ea0ddc0fc874506260642068cb1901a210fc26040d1834a068c5ea80fd170219dc5e7874f00c62c643b3859b01a214bc1478109115612fc3a283d106ed03465eb801d0ece018c07e81a317aa2f3c3a78b81044628ec47b81a50cee2c642cd813b0b3612fc54680d10256115209dc3d1027a2b8c56c8adf0e8a18f41bb8559025204ec14884a9032e04fa09ec1ab183e06942cd86ab08ca0aec4de81f90e2a07bc3078559161204a409e41918d561b6a09fc6d3161104ee58c8767026e258459e813f093a04ec1b987a8827b1b4c1ca412b932219d207ec0fd089600ba08ac40d02a503f60178b19087e130207bcd731df23c0431883b90a2a0f4c6af404b89121f54467812500921d44025817a80c7018c5c0801d03462f545e7874f16321d9c0d681ab183e06942cd80f70896298c532847506ee1cc40fc83130db60a34355836303222a5c33e82770af626cc4db81f917ae0a544d340f7834a068c5ea867703d22c640d58c1f0b3612345518bd7064e229444e822301a212f423884b7097207641a8831308ca26f40fc803903de03f40fb800303e601a420284110ce103462178c1f034a166c35582bb03f210b40f78b0906ea1562031c1ad035600bc223806311322f5a031cbd71e8e00740d18e2d005e10fc2258c1f04122c646f9829d06022f5428c8e43044a39bc52482db0582108c5848b35167a2f3c78683390aa2239413b84a10fba0ecc0598767153e2df45bc8fff088e06ac2329011013e3e147ea8427034a3fa420481b1010e088c4468d730ed6126c22682690bd221ac2fa821d058e083426d900911f2221c352890b1eb63d3c34882d3067627d41578aa500c502fe6b9876a80c70dcc12c402f979e307c06f8a6314ca1cc419c859b0b12027c3b381a5005e11dc41e81430f420c42017cbd7017e23dc5e78c1f01be298c53287310672166c2c4809f0ece068c5ea81ad03560694055822301a21a2c01781c115c22b5456d8b3d0d5620f44a2846502862234031831081a32f3c51d88f7183e298c532873111be1d9c19c81a317aa06942cd84750c7e0bcc40a857b02ae1e7a031c1e7080d00be5e781a317aa1a2c07b8a3b11be1d9c0d581a50b3600bc3ff8143062215ec4d4885f102e205428f863d00c61194095879f0d5621e456c829280c7102446f87670672166c09e828d00c61aaa017cbcf03462f543458409035606942cd820b0692))) (q (ReplayFast.packedGroup 6 0x2232017c3311166078c5154007800e00bc2cd8bcf06720ef43b38b8116320f4401f85d1008a29943988a3b12c9011658c800717021d9c5e78843103626d447b858a807f0074008805708ca088c10a4007808a1124003803f046a01f43838060807f00742cd802f067202a4003852f008a10bc58c87670892111c232844b007e12240268045091200742cd802f067202a4003842f087e1d9c224844708ca112c5e7846f119217042e280b2809b2a7c40d84cb099e131413b806d075a0dfc338804d1016063c0bb406d8fba15341118214807f0114225842f013a206c13b801d088e11242328339005e02dc00e8045085e10fc58c844b005e11242238465000e14bc14784ab023e027440d8277010a05940b8823b04721964110859b067202a41bf8bcf1476093c1918bd7015600fc2cf806d012a029a05bc7dd0a9a088c10a40b3851e2c6419c859b11ee13043c9878d044202cc297818f049e05ec26180b681671f7413b8a9d016617b420a83a8816f01341bf40a98b7e160c23d40a781e214fa042c7fd044e202c2a68084813b007473780bf000e0a3c04e8df3075e1e8c1808a4904f200bc19c8045085e23240fa82390b3611bc2e08449088e1194225843f16322f548088fd51e8e3fa45e78a3b0cb238b471b86fb08c6108c053874307a6024c5eb40a79f0a3ff42138ef90cc617a443585f5043a0af410684db201223e444386a51eb60e4413580ab17ad027600e80450892111c2328a26810b0ce43ee80a70e49019e11d82b8805b1a641f84007808a10bc58c8767003a1124223846508960ce45e788f70e7a088403385c50b7e153405b804500ce153400e85bf0b8a11242238465089623dc2178b1904421cf43b383390b36037c2448007046a1d5c01680d3013a117c13b80a9153a07cc2658114800f011406f848709122f3c21f88f7085e112c32f8b7d11362cf45bc8737003a019c2df85c50ba2112422384651632088439e8df3147640447ea8339084e3d1c2cd8fe9017e39bc5ea8e430a3208f40728c731c5a097c1808a4905b60b0421180eb04720ebc04284910196039c12780070e861eb429f850702f503ae00e80450892111c2328a26816f071c40d827709421f7422f8525031e12443ab80b717a903965ea804501be121c5e7843f11ee112c32f8b7d11362cf45bc8737003a019c2df85c50892111c2328b1904421cf451d83390b3602dc24880cb01ce093c4388811000e1d0c20087ad114614fa06fc045003a037c5ea801d179e011421780670ba2037c7218ffd087e23dc225865f16fa226c59e8b790e6e37cc224844708ca40447ea84271e8e3fa405f8e6f0a3208f4716825f0602292416d82c108461b7c111849b111a021206fc449088e119411a8a26816f007403385d1008a112c21f88f7085e226c6f990111faa109c7a38fe9017e2f3c73780b704720ebc3d182790602292416084231c5a021205bc01d008a11242238465144d02ce1d38360810b390c7c28a3b1e1a38dc37d82690bd221ac2fa821d057a083426d900911f2221c352890b1eb63d3c34880f680cf007401780450892111c415406391f20a6c80483f080a327147ee4045808a14bc084853b17aa022c009802f0672166c2b785cf0b7e17142e885a311be2f3c47b8a3b00a2298c532873113fa18240318bd706721c040a08465040601fc2cf808308ea025431d88e70c7e03c42a0405191ee004c58c8767179e007440d8a9f098a014447b80130d36080c0558bd680a309dc19c8001037611945eb8593044222641278a78808b00bc19c859b0ade173c2e88bcf11ee01440598051003a00bc19c859b0ade173c6f98bcf147623dc7868b190ba23e1480880bf1c5a097c2d18fd511be1d9c2138f471fd239bc3da8c730f66019c53184750e6211dc249863f0c3e09b44fe8ef90a622c1419a80450c12164459e808503f6081c3cf83af038a073436b8e3702fa2924093811f0582247c37d88b308460bfc78085e91e2a21ac5128f4f1216221c47c85f9043a0af410684db201222dc3b0837302ae1212042cbcf005e0ce42cd856f147601443d9806714c61cc43da8475092618fc47b847704da01142e889fd17ae23b446f8767044602dc18383c30f3e203c2ec81cd10be02144d640b7834a1ec410d40b397aa08d40598a6314ca23b40a78477071502ce5ea823506ad021612186b880cf01443da801d005e0ce42cd856f0b9e37cc5e78a3b11ee3c3458c85d11f0a404405f8e2d04be168c7ea85bf0b8a077c46f8767084e3d1c7f48e6f1036130454f869b03762f5c77c8805137e164c2c882210662178c2118223138e0c041d78a491c6e247c37d82ff1e0217a478a886b144a3d3c485888711f217e410e82bd041a136c8048ffd013e133c266822f03e603bc01f860480a300bc19c859b0ade173c5e788f70ba20e3c3b3805114c6299447680df17ae00bc3b388df0672166c2b785d100a229945e78a6311da1cc451d88f713fa2c641c78067010a2bdc23b868b02860c4412a885f0f32205c3f687f50a9604d432b81e70cfa1e1c05b408580ce049c5e788df005e166c2d183390ade173c2e880511fd21d9c2e285bf1faa40447c28df30446299453188ed0e6228ec47b89fd0c12018c0598207163214c4312817d0f3e0214075895081bf2f5411a838b08ee050c3d08310816f) (q (ReplayFast.packedGroup 6 0x88411d83310006043422d8fd50812010c19c842704461b7c10a8e2d035606b40e5803704d23c0478685e91e2a28947a7890b00620b344d1829b05e2014401c8f8510b63f741509009008e136c097901080a323645f1850302b5012e3238bd514b2115c29b8ba10c7a18d453581c30fa50126808832a808b08e43fd403197aa146472185ff1386221419d402f87c20112001c8f7003a000c2df85c50672001c111802f0a9a11242238465044200c45eb80ab0566020c0474031803a39bc05f80071bbe35cc12687a30006307c111802f0892111c232821b046a0c045248bd50a3209e47218239044210bc7ea854d089617447c285cf202216fc2e28fe90672109c7a386df179e3c341608a3b0cbe108c5eb8ef900861024159891f02a6238428180350e7a2c2c22f8b7d16f231b46f98b3d04ee0b7403e834d11ca3c841518a091c5a0bfc02586fb13ea3ff4780833b1306270c140402f803a001c0178013000616fc2e28c1f006202d40558bd68063166c0ef852f0212022c13980130672088c110821b02ca2f5c02184090282288c03f80830a06032402a8be2805f00740038bd7021a3f5477c859100862f3c00185d114763c347c285cf202216fc2e28c1f0b363fa42138f47017e377c6b9824d0f46088c36f8e6f03be38b436b8e3714920b042118031040e1b2c4df8df3069a0f7c44082691e0217a478a886b00920264042801d000e088c5eb8043179e109c2cd80030b9e40442e88f85021a3f547868ef91e8e16447378ddf1ae6093405f87a3183e38b436b8a490582108c01889bf1be60d3436f8e3707be220413485e910d6012404c8f011e2a1b2c4a2820703be237c51d85bf0b8a3fa41468051024e19741c3802f1482146c51280f31e9e242c44388f90bf2087415e820d09b640248058fff1fe22b842668fdd03da216c7b185ff1eb6270c4e589690676057409b87ff13ea357c3b0819b1c8a1bc428e40519e8e2f54721851913ea067c19d8050810b11941078123010a00bc5128f4f1216221c47c85f9043a0af410684db2012402c7ff84910dc23fc457080f31fba216c7b185ff1eb6270c4e589cf0ffe057438685bd0c7e1a1c6af408597aa390c28c89f50676260c028cf4f1216221c47c85f9043a014415e404994763fa47fe86ab08aa03442fa846505221b4c10e820f01f20af43ff80488063007473780071bbe35cc12680bf0f46000c60f8e2d0dae292448f81df021a3f5402185d11f0a173c80885bf0b8a3fa42138f4704462f3c110821b066208e411a82ff17aa00c42f48f0110d63c545128f4f1216221c47c85f9043a0af410684db20123ff47ff86e115c2027451780ef0c09000e47b800280bb119415f4037828205fc01980b5057d00d619c82230566140c021824b0442289c11d845f049e09dc2ed8a608007166c19c80570006107c0d6812f17ad000e7a3801d1cde02fc0038ddf1ae609343d1822307fe0c0452482790b3638b471b86fb08c6108c1de8fd50672015c5ea8fe9179e4044001844b088e28844158465057e08e411d8231034a06b42a8803717ae3be41258409056602ac0a988e10a063c34127845f147615a42ed827704de0b5416e8087103a239417186f3006a3c844678b7d16f2141c0b98171148e07cc255809705220e4c27181e1048a104c59e8aa517ca3e1412c81b715560c82001d0111e8e007473780bf000e377c6b9824d0f46088c1ff8301149209e42cd8e2d1c6e1bec2318423077a3f5419c805717aa14647218fe9084e2f3c17886270b0606b45eb8ef9008610240a08f010cc63c342f48a3b1e2a021402e810b020e044c08b869f144a3d3c48582cd000608ec1188201013a357c04f82c9077617d419d821d13860b1c2ff82e480bb021400e8e6f000e088c1ff8ddf1ae609342cd8e2d1c6e1bec780833900ae189c0d681411e1a3c547a380bf0f460c04524827908c6108c21386630bd2102402181a505e2160c1de88df03be3f547f48bcf00ba08ec1188201066228947a7890b059a01dc3b085f5043a0b1c10684db201223e44438f850eea104c33888d90a06288a02ec085003a39bc003822307fe377c6b9824d0b3638b471b86fb1e020ce402b8627035a05047868f15179e28ec7a380bf0f460c04524827908c6108c21386630bd206941de88df1faa390c5ea8fe90dbe0e0436886cb1f0a37cc435834d033e3d3c485888711f217e410e82c7041a136c80489530ec2061c2db805c813b28ec35989848007000c11183ff17aa166c19c8381137a1b2c355828d026a02644a4407797aa08bc40a8077069e04a42bd84c9103a05b44eb4085803a39bc003822307fe377c6b9824d0b3638b471b86fb1e020ce402b8627035a05047868f151e8e02fc3d18301149209e42318423084e198c2f48043077a3f545ea85191c863fa436f8239137a1b446f986ab1f0a0d3404c886b13ea067c19d8f4f1216221c47c85f9043a0b1c028c20d09b6402480586e11fe21344028407d8812093c041837b06f209dc46540219e1a0074737802080db105443f406797aa1a445d08252809b14cc0334007809a10fc003804d08962c6403a406190f228f4449403f97aa00fc17b404d800e01342e788f7150501365eb86270412001c47b8339035606b42cd857308de296c13b8a8306b21f12022cacd159604943f1403f8446) (ReplayFast.packedGroup 6 0x1b2c5138b8108ea2f5c021806f142632345038a0f0d5e01a401e850f16061cf40368067113a0532037c01d000e00c42e88003179e28ec06286cb144e08d436283bd17ae1b045c08bd5047208842cd844f0b1624842b9820f0f6600dc470807c807b010c1118a230f4a00f40b68165100501b60038043003a00c42e88bcf000628ec06286c50d82173c23a8b810d96289c11a8bd50b36088c39e8b0b154a019c44e88ed0ebe15ea033c2e3139a2a5201bc9b5026500c647b8067006e2f3c00e800717ae088c1ff8bd5006210d40018b81147601b451d8a59006610d40218223034a06ac0d682bb06260e34144827b04c609dc3e982e3159e2b4c30a806f0d960312037c189030a010c1118a27111a05940b6803500d210142088599096901b610a86cb018900de00e8bd70062004c01b403180622f3c51d80bd00061b2c062403197ae00c452c806d0a1e13ec03a406d979e0074003822300ce2f5c021800317020ffc5ea888d076206940188647167629640308a3b144605640c584c90abe0cbc0fb863d026e0dbc5618ac7156225ec3df8a9f162a28ca018cf0d1df2001c00e83b1039639bc05f8ddf1ae6093411183ff04f21e8c1808a490f06247c1b281a5144e2f3c5ea888d0006019c5c08bd70086166c03b8339076206ac5eb81ad150a40442cd81cb034a088c1ff8bd5111a289c1108fd500863be42c4806f0b361624021822307f61dd401c806d02b6143428180310ce101be03e85030a1a166c2c48fe9034a08ec446822100de166c2bf858880df148c19880811ffa3ffc3748ae100dd02067868f8506420dc406d407d8476010c1118ab914461e940ac818902da059408781670962044406a84d30a4611cc037c03500d101b60b6816b02ca1b5437940678b360f7202ac90b00a2221c47c802e80a33d8c30082171eb500d651d86b3106900c61e480d5051a1c54379402f8bd2216c4358fdd0bf23fc480582ea800723dc017844b17ae001c19c8003044600c42e7854d0566238403a4031805e01445e78003003a0ce40038bd704460ffc5ea80610896043420480430496088451383b1111a08ec0d281ab035a15442ad8647056623842818035049e117c5be84d504ee0b543f288e50de62034283873b167614fc22b803080a302d405c8616806302540ff402f803a077c001800717ae043422d8fd50812010c1258339084e3d1c5e78a5900a202d401885cf183e1714103802f0b4215cc2378e2d00ce050409086190992041402a8b0b15321b4c0a287c704ee0c5c173406797ae3be42c88e6f1bbe35cc12680bf0f461b5c5248783084638dc80880bd1f0a010c12586df1e1a01d44df891f11c2288c11488d906620bfc2f4886b00ce2f5c204853708f20cb43ff82e7041e1bfc23240679eb61a94443829b043a0af410684db20120a2c7ee885b1ec63d3c5128f151e02220c6f9834c805f014401885cf0b8a02f47c2800717ae1b2c001810d14b2077c2048bcf17aa0184033846f1c5a01b451d80750cbe238408d8b1505d2288c13b88d90fc20914017406d803a001c5eb810d1faa3d1c77c85911cde02fc6ef8d73049a1e8c1808a490f06108c2138e370df6198c2f4886b2022000c52c845b0086092c36f8f0d00ea020c47082290661019e02880310b9e000c0038bd714b20ce411182b311c201d202ac4090086092c19c822311c20ba455c8a2304520d741b588d9063201b4473402f959a00ba018cbd708120ce40189011010206ac20f403197ae0ce405c803102fe166c36d4031817a3e1401882010c4d00c677c801d1cde001c11183ff1bbe35cc1268e2d1c6e1bec7808f0d1e2a2f5c0868fd51e8e164405f87a3060229243c18423084e198c2f4886b1c86000c22d86df006201547ad86a5110e0a6c10e82c7041a136c804828b1fba216c7b18f4f033e37cc1a64031803a001c11189bd1df239bc1ff8ddf1ae609347168e370df63c047868f1517ae04347ea8f470b2202fc3d1830114921e0c21184270cc617a443581df0006116c021824b00fa00740038223137a3c345eb810d1faa3d1c77c85911cde02fc6ef8d73049a1e8c1ff830114921e0c21184271c5a38dc37d86630bd221ac7808e430006116c20483390dbe2f3c22b80670a0e37cc1a6857d1e9e242c443829b043a0b1c10684db20120a2c7ee843b0f36216c0c1806f006101f67ad86a5110e0a6c3cd821d058e083426d900905163f7442d8f631e9e2894790833105a208a202acf0d003a001c5eb810d1faa3d1c77c85911cde02fc6ef8d73049a1e8c11183ff060229243c18423084e38dc37d86630bd221ac7808e430006116c36f8bcf08ae019c2838df3069a15f47a7890b110e0a6c10e82c7041a136c804828b1fba14b442d869309a200c2028c003003a001c5eb810d14b2077c22d8fd51df2164420480430496109c7a380bf1bbe35cc12687a304461b7c7378221144e08d411d8301066229243c1842300fa173c2e890111f0a02140288e2d075a38dc37d86630bd221ac0418f0d00ea0c6420a88e105d210ac3d2826f01d20152042c07d0b9e001c5eb800314b20ce411182b311c201d2041c24d1c6e1bec7808f15144a3d3c4858031110e01fe42d829b1fba087415082fa80fb3d1c5eb8ef90b22007473780bf000e377c6b9824d0f46289c11a830114921e0c21181df0496)))) (q (q (ReplayFast.packedGroup 6 0x23f47218661004e1d844c68062816f3e1444a805b136201fc3b040419aba13d46b98bcd179e1dcc04e87a31be6145435f8513043e2f440028e6f14920b6c16083bd1faa109c7ad90111e1a2f645eb85d101663e147a38ef90846179c4358041120a38b405ac6df07bd024e6f98bd11eb600147b18e6f1346009c17a85fd054e295404985f91faa073a059c5d1018900b62fa89a3005900665e6843d17ae006446380870a2d02c650d8b150aa901067ad8f471fd209a4780808b1e2a221c47c85f9043a0af410684db2012402c7fe8fff0dc23fc426784d1008102ae093852f030102a60028bd08067174401940a79df219ac7a7404597a214bc349804509b9001e58c8006807314a421d81490071027e7fe8fff0dc206a204ec13917a10036786800c813738b42d240998ede2e845688b3b14b21c3a04bc6730eed024e52a83db068d01c6339807105f101fe342807e811f1a3c03981010d1e1af403980fb0f110086045805d1e8e3d3c03c82f51eb63d8c21388eb00420ef47ea408b9eb6109c3524089979e3ff47ff86e112a62b8404e82390b4d02166f9805117a1020e1ed83cc805f019c4438fe90bfe01a452a842704123f54017404b80962f3a040c235126901fe33987210cf501f63d888130ede055203dce2d0dad01e67ad842704c901de431852680e709f40d3406f8c2e24ea036c067110e3fa42a785f50b0a3f5401640698bfe23d2033c4271215017621385e880ab2f3c51b866680a72b2c56683e11575014601b83ba80971c8c2b5404797aa049c11a859d0b8d010e6f9815c8083289408c403f808223ea01ec4e5084e0a9a01cc147016100de6ae8867179900ce4c483ee80433f741508021005e08747f482c708b60c7a018c2d31e9d009e77c82ca80430a6c2fc845b1fd1000e0018bd8803b224404d400d92f20d92003c4770981000e47b8bd7000600741118bcf000e08d432a83810d9628ec06240078062000c5e78027000e00cc00685cf0042010c2258223147601d4062811b0d661b2c03c86c28043000c0188223000e004c2238465179e009c51d80c50d66024a006c007006600c400680b50c2d0036018801d088e0afa003c02700062f5400380430062112c1118bcf147600342e785c50b7e155c2b080c50cbe1acc365802100c22cec315806d07ca01d40a688e1162a288c519803f012a1c241488a7101c60eda010c01d000e000c0068027179e28ec03380c504461b2c51386b30b9e00c42ab8b810086112c010818702da059420480690072185428782870956233c3e98a9f113a00f2010ca3b018a1b145c08bd50086112c0ad816105c6143c26c889d1616053401b8020807b1d7c39840398e1623c2010c4c90b1628b450789b701e90036018800d0062008405c80b50c2d008600380210306062c0338bd50abe134400e8e6f017e377c6b9824d0f460c04524827905823c345e780030062009c77c891f04c21a8422d8187130e3e145c08fd50a32390c02182230dbe22341d88e2d034a072c6f9804b1e020d34039857d13ea21ac048833b110e270c14d8f5100a2216c7ee82a12012011c26d843f2021003622480070042061c0c18987179e007451d8e6f017e377c6b9824d0f460c04524827905823c340138f850006019c7ea8bd50a32390c021803104461b7c7f4859b087e111c808846500ba20ac4de888d001a06940e5816b1c5a25e41b28df30de60d344fa833b1e06103c0058ef900721464716834d13ea0cec7c28b8105a20b6479086af138618cc7a886a100a900e601e86b30d7603b47ad8038807b05940b6804304461024517870b0c2900e64a9805a804300740038e6f017e377c6b9824d0f460c04524827905823c340138f850006019c5c08fd51c862f5402180310896088c53d815b02c20b8c808850f0a1a140c2648079114a3be448f8075179e00740038a3b1e1a000c5c08519008600c46b982230dbe377c7378fe9088e119441589bd044222340d281cb047608fc71680351e020d941028d5f1e2a00840058f511216221c47c802f1ec63d6c3488296804f000c033801d000e010c018844b04462f3c2e880bd06961b441df83fb044200f411d81a5035606b42a880390d5e0d9c3ba822b004e05ac155402797aa22345c0815b02c20b8c2878503099209dc4528a9f0af6009c4ea8035102a20640e882fd07261ad402983830111019e2178030807b156c2ab8214806323dc5eb801d0062000c2e88223179e00f411a83810d9628ec062403d806200f4021800317aa019c5098c8d140e283c5e785d10b9e018452c8003044618ac32f807507ca26fc41e86a711c21abc0a6822c80cf007401885d11f0a019c7ea8e6f017e001c6ef8d73049a1e8c1808a491df2000c5e7858b13121b7c01e85cf14b22f544c88df3069a282437d85910f063c043e888a900e621ac7ad85191c86010c22d8b812022088c4a2839d00ea1cc46af88e10ebe1e94511832f00f6062c716855f13ea1a7c12d82cb012201ba036cbd5174201b2037cf51110e3d8c03f406d97aa28dc34882e107c60312033cbd7003a001c01885d100062f3c51d80c50d96171411185bf0b9e00f436086c5088601d447082210d66307c51181890b46010c2c785990a4603741ec80cd04e224ca01ec59b003a00c42e885cf0006001c1118bcf1476031436086c50d66) (q (ReplayFast.packedGroup 6 0x17e403e82c7041a024436c885b1ec6014c0508ef88173166c5e8804d0a5e0a3c19c81a3084a1d5c0ca88d8816f2f6419c859b17ae002c1a2808f014a21bc06184490db502d65e786b3179901262fc80488107020417f86a5110e0bd44f489eb1ec6216c52a85f900fa020c163408f97b2173c047406d8dca27ac48f80b500ce01b205ac6b30cc63d1c5088944814f2f442978bcd179e1acc7fe8fff0dc22b84235854b0a8208e443c88710a0e169c0bc8953030a11a450d80e6807f2f445e780d70796042c2d3803f047224042a5408f80162f446f98bcd179e2f642e886b31f0a2f5c18e8d5d09ea1dcc6b9809d0f46087c4a2883d1476286c5088a0b1df23d1c05a80a714ee26740038ddf0dbe01741ea80b71cde292446887830f92198c716815d11ba27ac033888700db3fa421383bd00da3f5417a808e816f2f3c51d819d12ae0cca053cbcd179e2f642e886b31476251450d8a0b016a28447a38ef917a23e146ae84f50ee635cc04e87a3043e3fa47ad8427077a2f4c7168fd50a32001436b80150be239bc1ea8783120a029a05acbcf1ffa3ffc42a88b70dc22b84057c3e11309029e3318853011621ac443808e807f0f042858303007d027e52a85f900fa0af4041c20d010e020c048408f91f20a6c04780870325002e04f8bd9001610fc31381ad03562f6421f8bd7150a2f4204fcbd90b9e002a04bc0870419024e220815d1e060972048d00b07d5023e8048210810f40241f540819e061f4203ed011043901de13085e680df17942f3406d84c217a2031c5e50bd101760b1851280b72824289405982de1fda02ac16f1ea1014e5128f5080a301645e8404f80a62f3a01acb3b015d00ce0278bd0805f01bc5ec402d813a0b0a013c5b5015100865d0807c803302045ea401780a22f42007c00f002d005604e8df30a2a1afc05a8bd080231f0430b8014801b0b6c160400b979a2f3c3598a3b0096002c0d28bd92022307c0d18e431e1a357427a8d730ee602743d18df30a2a1afc289846d1c9a2f4c28c8e2d17a201442bc8979043e0b6c160800d002200847a38269005639bc19d82d31e9e019c02e86df179a2f3c3598a3b00960f1c016802b1cde00847a38bd30a3238b48088f0d0ee635cc5ec8fe91aba0ce421383bd1faa0b342fa821d058e083426d900911f2268c2ff80271bbe217404b801913863be2016cbd3179e21543b0871900fe025c438886307ad00ae5e9868f179e1a441e388f714761acc4268873011e00ac32f89fb07e6286c529402197a626245c0897306be23a403f8762802335746b98bcd179e1dcc04e8df30a2a1afc7268bd30a3238b45e880510af23c347ad8005084e0ef42f38e6f1faa0cec78182d301221b7c1668f0d1aba35cc5e68bcf0ee602746f985150d7e39345e985191c5a2f440288579000a39bc19d82d3084e3d6c3598a3b00963fa40088bd30a3238b45e68bcf0d6628ec02587731ae63fa46ae8a1103d225cc6ef8337131a23e42fc821d058e083426d900910aa1d8438c866100fe21c443c807680233d1c7a78079012623e46ef85f910ba087404b80ce80172f6419c8bd90042153c2c28bd311922f440058033179e0f1c5e686b31476012c47b8bd70b3611640088ddf09262c644d4827f10ba1d9c40d8a29153e021c339827703ee06cc56b8add0f661cac3ff879f116a2334283823912460dea008c42717b200842a785851faa357427a8d73179a2f3c3b9809d0f4637cc28a86bf0a26087c5e886df17a638b41ef87b905b60b0400580331e8e108c28c80351cde2414134805d20223c345eb8a4b02ba0b4c7a78067059a00bc7868d5d1ae62f345e78773013a37cc28a86bf07be39bc482815d05a63d3c5e88bd90b36015c00886b31476012c7f489930f82390c257802700aa17fc3b0802c805f3e14017806d013e3be201ac68f11ee2f3c039833910e61ec4015899d0c9a232401a4033979e2f3435988f717b20da43ac84290cf22e041a0854f06da00cc1f680c10186185c4cf40338d1e084c47e83c30d3900865e68bd300161a3c5e78691078e146447b8a3b0d66357427a8d730ee602743d18df30a2a1afc2898bd120223c3410f8bd91fd221ec2e88033067226747c28343128a3d1c0398a0b1df239bc14183d514920b0421180071bbe1b7c4688e2d04d23c04525805d13063d3c033888705ea17d410e82bd041a136c80488f914aa3f54034891b1c860282003c49308ea001a005c4271eb6357427a8d73179a2f3c3b9809d0f4637cc28a86bf0a26087c5e98bd1000a39bc52482db0582404447b86b314761464020800b1e8e108c2f38bd90b3638b419c8057119200441de8fd500963c347f486df07be2414134808b059a00846ef89a90ce61d8402d85f51f0a0fc4804899311f2390c05380788043357427a8d73179a2f3c3b9809d0f4637cc28a86bf0a262f440028e6f14923d1c1ef890504d23d6c10f82db0582108c2f38f0d17b23fa40ae82d31e9e00840498f851326390a005cbd91c5a357427a8d73179a2f3c3b9809d0f4637cc28a86bf0a26087c5e880051cde292416d82c1077a3f5421383391eb614643598a3b00963c347f48a1103d2377c36f815d11a23c0c1698979001a002c04885e7059a02dc7868d5d1be639bc6b98bcd179e1dcc468815d05a62f445ec859b00ae00447f487c11326) (ReplayFast.packedGroup 6 0x2182011c0e11275007600e800711ee2a0a00ecbd917ae008c5e88bd5049608d408e83390a5e0754098801d011a0c3c23f402397b239bc27a8ddf0b5a211c5248ef91e1a247c0148f8517a2008c443802f1be6137a017c6df1cde38b405d40239df200a4011402580fa021c10682bc80473e145e7802314762f343598bd5034623dc5e88235112a02cc1aa80250425008e7a383bd1cde357427a8ddf0b5a211c5248f0d123e109c7ad88290f062f4436f8bcd179e1dcc6b980230dca01bc2b180071faa116c14d807d057a08340438e2d1faa2f345e787731ae639bc6ae82c510b63d8c021882c80532f645ea85d117a20eac06180c1005100b61fa860905dd009e1628096804b2f645e8800710ca038401280268053068c2e88617067d009e5ec86170c4d002e7868030800f2f64003843f001606d200ec52b0039008e164809d0a6a0b5c73780051be1007611b880a803317441f480c30182185c2b740179df2016200acef900a9001e5e68bd900162f545e88bd3000e001400a88f7179e28ec35980c51e8e2f345e786b317b2002c0038bd117a6001406c8bd70c5e23dc51d8d5d09ea1dcc6b9809d0f46087c3bf8df3006e00b40068f0d17aa068c11a88650032011c7378e451f0a3be448f80170082396c011882f00be231c01386e90116221c036401797a208d401788db0052009401c8218802b1744022400f96fa02c2003cbcf179a1acc5e8800b17aa2f645eb81a3046a003c2e885c50b7e18dc00388f706720fbc53b862f133a09f41998651006a1d5c032854d06f9001e6ae84f5179a2f3c3b98d73013a1e8c005877f043e2f446f9803717a600b416d8bd9001e174477c87830c6e3d1c7c28bd5034639147f48e6f000e2f6400580d8800f3c3419c83ef14ee246c4ce8fd5000e377c36f82d7053e09a4372882d002a019c4358887013e01a4716815e801f2f640058bd503462f4411a87cd012a049c2ce8bcf146e2f4c5eb8bcd11ee005c022884d03ba0ce443683f500760ad4007850707a620fc328801d00c900ee5e88bd50b3a068c3ac8459067215bc2238bcf0d6628dc47b82350f9a0254017805104061b4c328833310421e5c3ca883f133a22f42b688970f1203b41f983990a95005e47b800b17aa2f4411a8bd903462f345e786b3024e16745eb863703fa111c00b853906720fbc317899d04fa194426c805100ca00ec385401780162f545e78bcd0c6e07f47a38f851aba13d43b98d73013a1e8c10f877f17a237cc01b802d007e00347868bd9034608d43e681270b3a076c0238e4500263fa45eb8e6f1c5a005c3d5824b0dbe084c496876d04d22354017802502ea10ec29484950a3614b4241861502960634459826f06b6377c08182a5053e0c9404180a3072e153a022c1a3008a0fa446d4045846a068c2ce856f00ae111c3e08212807f2f6400580d8804f1b7c29a4013813a0c32005c01317ae023c0058bd9087e13fc5e84015884e040a009cbcf179a005400986371e8e3e146f980371aba1dcc6b9809d09ea1e8c5e886df00b6087c013800b0d2228dc359804517a624447378a4905b61a3c28c8bd70a5e00fc5ec8345063a01240d281a3089a06b40d582bb1c5a390c2318623071a07e41428085040211d419d8939010204a417f8385020622243ff88cd1df2184c46e8fd513d621ac0294049804e2f3c005808f17a22f4c4888bd717b2092c49680490b0a09d42178509015a153c1a983050b2e1634156803b05d90126005808f002a2f3c348802717a228dc5e686b3008a2f4c7ea80131f0a37cc01b8d5d0ee635cc04e84f50f461b7c02d821f122239bc52482db0a3238b4253890508c62f5c297803f0c6e3d1c18e80491c86021419d808105fe040c4358bd904963fa42cd804d014e17d403e82c7041a021c47c8887121627ac46e8ef880932f443ab814b0ed9004e5e8800b011e2f5c0098bd8804f357427a8bcd179e1dcc6b9809d0f46377c02e821f05922f4c5e886df1be6074c3dc82db1c5a11042318bd700161acc29780150d2228dc022803f0a32012431b8f471f0a0c745ec8027034606b40d58e430c46026c48982010102024c17f806313d6019c44382f500a60ef47ea402797b20ce45ec808f0a9e16147ea80491f0a357427a8bcd179e1dcc6b9809d0f46377c02e821f05922f4c5e886df1be6074c3dc82db1c5a11042318bd700161acc29780150d2228dc022803f0c6e3d1c18e88c9004e39bc0ae808105fe040c435824b1fd2166c02680a70bea01f4163820d010e23e4443890b13d6237477c405380ce221c0058bd10a5e00545e78a3717ae2f641258691011e3fa447c85f900fa0b1c10680871016029a024cbd917ae002c0478bd100270d14009886e804f2f4c3478bcf10e6009c3d8830911c6040407d8a6311fe1c6c1674015811e08247ea8bcd17ae002c0298bd9068a2f44009886f1f0a109c7ad81e91e8e38b46ae84f5179e1dcc6b9809d0f462f4c0548e6f0bba01ec5248519002a2414231885310d614bc05a831d1fd202e472180850676020417f808b1476221c02588f901120122029c08f17b238b46ae84f5179a2f3c3b98d73013a1e8c5eb800b17a602a473785dd0a32377c02e81bd0be2241423180b71f0a08247ea84271eb60c747f48bd11be61b7c0ae808100ee21ac05c8e4301261c14045888711f2))) (q (q (ReplayFast.packedGroup 5 0x49c0638028800b002c0028bd080170ef40058bd7001e2f642e880148017001c52c8bcf003a002c3488a37179a1a3c5d080610d662cec47b83e5128a20f41a18a0b133a2704027800d0e1e06642a2400f803a002c0038a59179e28dc5ec8bcd0d1e2e8403086b308f22cec47b83e500ea012c04c865f0d2a238458a8787001e2f345e786910d1e001c5d085d1002211bc5478a4d0a7a07aa008cbcd179e1acc51b804b000e23145d08011141627bc0278681049207240574011979a1acc3c4819b0ebe1264017400f90ee1edc5058771009e1c3a005cbd9077a001c52c8a731cde002c2e88bcd179e1dcc6b98d5d09ea02743d18ddf00ba087c52482db000e116c7ea8f85084e3d6c35988f714762f4405986df1be63be47a388d10f06198c716885301160574435888711ba20b414d8f6300fa216c01382bc80170ef400380111be600dc5e886df0ece296458c8bcd10ba003c5e786b3003a01840118f471aba13d46b98773013a1e8c03d821f1cde292416d845b1faa2f5c005831d084e3d6c28c801501723e147218e2d002627d4482833b08c6020442982ff10d6022c443829b00fa0af41068087058a216c7b189eb11ba3be200ac59b068a029443781ab003100466ef83391aba13d46b98bcd179e1dcc04e87a300f6087c7378a4905b600740058bd10dbe37cc4688463000e116c7ea8bd7063a109c7ad851901720d142cd80571c8621bc12b8e2d1f0a020404980770e0a21ac0458887053601f415e820d010e0b1442d8f63002a028477c400d91ee296403a865f162a007c3be400b877a00445e68bcf003a2f446ae84f51ae61dcc04e87a3043e146473786df00f62924006800708b63f547c28bcf147623dc5e684271eb61acc3b98d731aba2a0c0628ddf1e8e38b40de8df310a624140ae886b04d2002c0458f6300f2216c14d82c5004900461de800714b2116c7ea8d5d09ea35cc5e68bcf0ee602743d1821f003a2f443598a3b009601ec7378a49001a1b7c78684271eb614645eb8a731bbe3be4492891f1c5a06f448286e500de00441d58e4313ea0cec00b808b059a37cc05080151ec601e414d807d057a083404382c5054e00f42fe801b1e8e207c5c089b513621e7403f81f68023030c06083390b36015c008402f979a07dc2358070803b2f440038a5917b22f5c00e8bd5034608d45e68bcf0d6601d431788e10a5e011c3c080ab03aa13dc18583148047001c5e68a1108ba123200ec007003a23dc29b84570a0e2f645e880230b8a00a2011cbd517a208d400e800717b2115c28381a3004500a65ea82350a522f5c12581a3000e049c02384a5087605d42408615091e) (ReplayFast.packedGroup 3 0x1c52c8a8080132f540008bd90672003a000c00b000a00045e6868f000e151c4448bcf155a0084039846b133a03fa000c00d17ae0014005800711ee05a45e686bd146a00b452c8abd11c2114439682a9062a0c6c3ff8a0514160f943ac8bd906722f545e8884d179e002400081a50f7a20ec48a81eb073e256c2198a8f152208cc1d2859d03e601ac24281d7012a0fca000c00d17ae0014005800711ee05a45e686bd146a00b452c8abd11c2114439682a9062a2cec5ea8bd117b20e8411a8333000200ca006cbcd0016001400687b100550036002800708ae23dc29b8507001a2f62007c1a3123500365e88bd5046a)) (q (ReplayFast.packedGroup 1 0x173c5eb800505620adc15d8352800b2f440008bd709f6173c38b400197a6002c0028007179a296400080090d1e151c444800d0f2e07ac5498074801b) (ReplayFast.packedGroup 0 0x5e9800100062f42000cbd90b36000400284e70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40408200800900000004000000000000000008000a000000810240040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40408200800900000004000000000000000008000a000000810240040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40408200800900000004000000000000000008000a000000810240040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 45, 52, 59, 85, 87, 103, 174, 204, 207, 219, 229, 235, 242, 250] 0x40408200800900000004000000000000000008000a000000810240040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j11.mp hpred)
